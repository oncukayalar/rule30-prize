#!/usr/bin/env python3
"""Survey open statements in Rule30PrizeKit and post-kit submissions in submissions.json."""

from collections import Counter, defaultdict
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
KIT = ROOT / "Rule30PrizeKit"
DOCS = ROOT / "docs"
SUBMISSIONS_PATH = DOCS / "submissions.json"
OUT_PATH = DOCS / "frontier_report.md"


def extract_lean_snippets(path: Path, patterns: list[str], context_after: int = 8) -> list[str]:
    if not path.exists():
        return [f"_Missing file: `{path}`_"]
    lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    hits = []
    seen = set()
    rx = re.compile("|".join(patterns))
    for i, line in enumerate(lines):
        if rx.search(line) and i not in seen:
            start = max(0, i - 1)
            # include preceding docstring if present
            j = i - 1
            while j >= 0 and (lines[j].strip().startswith("/--") or lines[j].strip().startswith("--") or lines[j].strip() == "-/"):
                start = j
                j -= 1
                if lines[j + 1].strip().startswith("/--"):
                    break
            end = min(len(lines), i + context_after)
            for k in range(start, end):
                seen.add(k)
            snippet = "\n".join(f"{k+1}: {lines[k]}" for k in range(start, end))
            hits.append(f"```lean\n// {path.relative_to(KIT)}\n{snippet}\n```")
    return hits


def classify_topic(entry: dict) -> str:
    text = f"{entry.get('title', '')} {entry.get('abstract', '')}".lower()
    p = entry.get("problem")
    if p == 3:
        if any(k in text for k in ["apex", "myhill", "automaton", "regular", "context-free", "quadratic", "superquadratic"]):
            return "P3: Apex / Automaton / Language Complexity"
        if any(k in text for k in ["turing", "one-tape", "hennie", "crossing", "head", "dyadic", "rightspan", "excursion"]):
            return "P3: Turing Machine / Crossing / Dyadic Bounds"
        if any(k in text for k in ["query", "decision tree", "degree", "sensitivity"]):
            return "P3: Query / Decision-Tree / Sensitivity"
        return "P3: Other Computational Bounds"
    if p == 2:
        if any(k in text for k in ["run", "margin", "gap", "log", "recur", "color", "colour"]):
            return "P2: Runs / Gaps / Recurrence / Lower Counts"
        if any(k in text for k in ["entropy", "capacity", "sensitivity", "diode", "contrast", "density"]):
            return "P2: Entropy / Density / Capacity / Balance"
        if any(k in text for k in ["d 40", "d 87", "shield", "cascade", "oscillator", "white diagonal", "ray", "crossing"]):
            return "P2: Left Diagonals / Rays / White-Diagonal Parity"
        return "P2: Other Density & Frequency Results"
    # Problem 1
    if any(k in text for k in ["q01", "white-wall", "white wall", "zero-boundary", "zero boundary", "immortal", "death", "mortality", "width", "bwh", "separator", "carry"]):
        return "P1: Q01 / Zero-Boundary / White-Wall / Carry"
    if any(k in text for k in ["period 2", "period-2", "period two", "cq01", "alternating", "gate", "clock", "ruler"]):
        return "P1: Period 2 / Gate Clocks / Alternating"
    if any(k in text for k in ["period 3", "period-3", "period three", "001", "011", "t001", "ring", "period 4", "period-4", "ether", "absorption"]):
        return "P1: Period 3 & 4 / Ether / Rings / Moving Walls"
    if any(k in text for k in ["slope", "diagonal", "light speed", "velocity", "worldline", "left side", "strip", "front", "antidiagonal", "western", "eastern"]):
        return "P1: Left Sides / Slopes / Light Speed / Capacity"
    if any(k in text for k in ["factor", "complexity", "black run", "white window", "word", "presburger", "semilinear", "christol", "automatic", "algebraic", "emulate", "rotation", "mechanical"]):
        return "P1: Words / Factor Complexity / Logic / Algebra"
    return "P1: Other Structural Results"


def main() -> None:
    env = json.loads((DOCS / "environment.json").read_text(encoding="utf-8"))
    subs_data = json.loads(SUBMISSIONS_PATH.read_text(encoding="utf-8"))
    entries = subs_data["entries"]

    lines: list[str] = []
    lines.append("# Rule 30 Prize Frontier & Open-Problem Survey")
    lines.append("")
    lines.append(f"- **Kit commit (verifier pinned)**: `{env['kit']['commit']}` ({env['kit']['date']})")
    lines.append(f"- **Lean / Mathlib / LeanLink / Wolfram**: `{env['lean']}` / `{env['mathlib'][:10]}` / `{env['leanlink']}` / `{env['wolfram']}`")
    lines.append(f"- **Submissions snapshot**: `{subs_data['updated']}` ({len(entries)} total entries)")
    lines.append(f"- **By problem**: {dict(sorted(Counter(e.get('problem') for e in entries).items()))}")
    lines.append(f"- **By claim**: {dict(Counter(e.get('claim') for e in entries).items())}")
    lines.append(f"- **By status**: {dict(Counter(e.get('status') for e in entries).items())}")
    lines.append(f"- **Tags**: {dict(Counter(t for e in entries for t in e.get('tags', [])))}")
    lines.append("")

    # Section 1: Exact open statements in Rule30PrizeKit
    lines.append("## 1. Exact Open Statements & Reductions in `Rule30PrizeKit`")
    lines.append("")
    ca = KIT / "lean" / "Ruliology" / "CellularAutomata"
    eq = KIT / "equivalents" / "Rule30Equivalents"

    targets = [
        ("Core Official Statements (`Rule30Prize.lean`)", ca / "Rule30Prize.lean", [r"\bdef (center|Problem1|blackCount|Problem2)\b"]),
        ("Period 2 (`Rule30PeriodTwo.lean`)", ca / "Rule30PeriodTwo.lean", [r"\bdef Q01\b", r"\btheorem not_eventually_period_two_of_Q01\b"]),
        ("Zero-Boundary & Integer Form (`Rule30ZeroBoundary.lean`)", ca / "Rule30ZeroBoundary.lean", [r"\bdef Q01\b", r"\btheorem Q01_iff_integer\b", r"\bdef .*Gap\b"]),
        ("Zero-Boundary Period Lanes (`Rule30ZeroBoundaryPeriodLanes.lean`)", ca / "Rule30ZeroBoundaryPeriodLanes.lean", [r"\bdef QP\b", r"\btheorem .*QP\b"]),
        ("Coupled Period 2 (`Rule30PeriodTwoCoupled.lean`)", ca / "Rule30PeriodTwoCoupled.lean", [r"\bdef CQ01\b", r"\bdef CQ01Empty\b", r"\btheorem .*CQ01"]),
        ("Q01Gap / Gate Trap (`Rule30GateTrap.lean`)", ca / "Rule30GateTrap.lean", [r"\bdef Q01Gap\b", r"\btheorem .*CQ01Empty\b", r"\btheorem .*Q01Gap\b"]),
        ("SEP / RW / BWH Bridges (`Rule30SEPToPeriodTwo.lean`)", ca / "Rule30SEPToPeriodTwo.lean", [r"\bdef (OrbitSeparator|SEP|RW|BWH|SmallRW)\b", r"\btheorem "]),
        ("Period 3 Left Reductions (`Rule30EtherThreeLeft.lean`)", ca / "Rule30EtherThreeLeft.lean", [r"\bdef (Q001|C3w)\b", r"\btheorem not_eventually_001", r"\btheorem not_eventually_011"]),
        ("Period 3 Skeleton (`Rule30EtherThreeSkeleton.lean`)", ca / "Rule30EtherThreeSkeleton.lean", [r"\bdef C3s001\b", r"\btheorem "]),
        ("Period 3 Trap (`Rule30EtherThreeTrap.lean`)", ca / "Rule30EtherThreeTrap.lean", [r"\bdef AbsorptionT\b", r"\bdef t001\b", r"\btheorem absorptionT_excludes"]),
        ("Period 4 Ether & Lock (`Rule30Ether.lean`)", ca / "Rule30Ether.lean", [r"\bdef (Absorption|Lock)\b", r"\btheorem .*of_absorption\b", r"\btheorem .*of_lock\b"]),
        ("Period 4 Skeleton (`Rule30PeriodFourSkeleton.lean`)", ca / "Rule30PeriodFourSkeleton.lean", [r"\bdef C3\b", r"\btheorem .*C3\b"]),
        ("Problem 2 Bridge (`Rule30P2Bridge.lean`)", ca / "Rule30P2Bridge.lean", [r"\bdef ", r"\btheorem "]),
        ("Problem 3 Core Statements (`Rule30Problem3.lean`)", ca / "Rule30Problem3.lean", [r"\bdef Problem3", r"\btheorem problem1_of_problem3"]),
        ("Problem 3 Equivalents (`Rule30Equivalents/ProblemThree.lean`)", eq / "ProblemThree.lean", [r"\bdef Problem3", r"\btheorem problem3_of_kit", r"\btheorem problem1_of_problem3"]),
        ("Four Left Sides / Universal Left Side (`Rule30FourLeftSides.lean`)", ca / "Rule30FourLeftSides.lean", [r"\btheorem "]),
        ("Healing Bound (`Rule30HealingBound.lean`)", ca / "Rule30HealingBound.lean", [r"\btheorem "]),
        ("Closing Law (`Rule30ClosingLaw.lean`)", ca / "Rule30ClosingLaw.lean", [r"\btheorem "]),
    ]

    for title, path, pats in targets:
        lines.append(f"### {title}")
        snips = extract_lean_snippets(path, pats, context_after=6)
        if not snips:
            lines.append("_No matching declarations found._")
        else:
            # Cap snippets per file to keep report readable
            for s in snips[:8]:
                lines.append(s)
            if len(snips) > 8:
                lines.append(f"_... ({len(snips) - 8} more matching snippets in `{path.relative_to(KIT)}`)_")
        lines.append("")

    # Also locate where Q01Gap, CQ01Empty, BWH, OrbitSeparator actually live
    lines.append("### Symbol Location Index (Quick Grep)")
    key_syms = ["def Q01Gap", "def CQ01Empty", "def OrbitSeparator", "def BWH", "def SmallRW", "def Absorption ", "def Lock ", "def Q001", "def C3w", "def C3s001", "def C3 ", "def QP "]
    lean_files = list(ca.glob("*.lean"))
    for sym in key_syms:
        matches = []
        for f in sorted(lean_files):
            for idx, ln in enumerate(f.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
                if sym in ln:
                    matches.append(f"`{f.name}:{idx}`")
        lines.append(f"- `{sym.strip()}`: {', '.join(matches) if matches else 'not found as exact `def`'}")
    lines.append("")

    # Section 2: Post-kit submissions map (2026-11-05 onward)
    post = [e for e in entries if str(e.get("submitted", "")) >= "2026-11-05"]
    lines.append(f"## 2. Post-Kit Submissions Map (`2026-11-05` to `2026-12-24`: {len(post)} submissions)")
    lines.append("")
    lines.append("Grouped by problem and topic so we never duplicate work submitted after the verifier's kit snapshot.")
    lines.append("")

    by_topic: dict[str, list[dict]] = defaultdict(list)
    for e in post:
        by_topic[classify_topic(e)].append(e)

    for topic in sorted(by_topic.keys()):
        group = sorted(by_topic[topic], key=lambda x: str(x.get("submitted", "")))
        lines.append(f"### {topic} ({len(group)})")
        lines.append("")
        lines.append("| Date | ID | Status | Tags | Title | Summary |")
        lines.append("|---|---|---|---|---|---|")
        for e in group:
            date = str(e.get("submitted", ""))[:10]
            sid = e.get("id", "")
            status = e.get("status", "")
            tags = ", ".join(e.get("tags", [])) or "-"
            title = (e.get("title") or "").replace("|", "\\|")
            abs_text = (e.get("abstract") or "").replace("\n", " ").replace("|", "\\|")
            first_sent = abs_text.split(". ")[0][:180]
            lines.append(f"| {date} | `{sid}` | {status} | {tags} | {title} | {first_sent} |")
        lines.append("")

    # Section 3: Unverified / Disproof / Highlighted Notes
    lines.append("## 3. Notable Disproofs & Non-Human-Verified Submissions")
    lines.append("")
    for e in entries:
        tl = (e.get("title") or "").lower()
        if any(k in tl for k in ["is false", "fails", "disprov", "counterexample", "barrier", "impossible", "no wall"]):
            lines.append(f"- `{e['id']}` (P{e['problem']}, {e.get('submitted','')[:10]}, {e.get('tags',[])}): **{e['title']}**")
    lines.append("")

    # Section 4: High-impact genuinely open gaps
    lines.append("## 4. High-Impact Open Gaps Checklist")
    lines.append("")
    lines.append("1. **Problem 1 — Period 2 (`Q01` / `CQ01` / `CQ01Empty` / `Q01Gap` / `BWH` / `OrbitSeparator`)**: `Q01` is proved only up to finite widths (~52–53 in kit/subs); `Q01Gap` and `CQ01Empty` remain open in general. Recent work pushed white-wall settling ages, second-check losses, and carry transport bounds, while the general non-mortality / non-existence theorem for all widths remains open.")
    lines.append("2. **Problem 1 — Period 3 (`001` and `011`)**: `AbsorptionT t001` was **disproved** (`R30-20261110-2eb8e7`, period-15 trap), closing the trap route for `001`! `Q001`, `C3s001`, and `C3w 011` remain open, and `R30-20261224-280c15` gave a two-column / ternary-observer characterization of eventual period 3.")
    lines.append("3. **Problem 1 — Period 4 (`Absorption` / `Lock` / `C3`) & General Periods**: `Lock` and `Absorption` remain open for period 4. General `QP P` (for `0^(P-1)1`) remains open for all `P >= 2`. Notice `Rule30Equivalents` also has 161 `problem1_iff_*` forms — check if any algebraic/analytic/dynamical/automata-theoretic unconditional weaker consequence or bridge is untouched.")
    lines.append("4. **Problem 2 — Equal Frequency (`1/2`)**: Only 83 of 720 submissions touch Problem 2. Recent December 2026 submissions proved logarithmic lower bounds on both colors (`log_{8/5} N`), accelerated period transfer & logarithmic margins for center runs, and uniform entropy contraction strictly below `lambda`. Quantitative **upper/lower balance bounds**, **discrepancy / autocorrelation / block-frequency** theorems, **sub-linear error bounds on white/black gap ratios**, or **new unconditional consequences of Rule 30 asymmetry** (beyond rules 90/150/210) remain high-value targets.")
    lines.append("5. **Problem 3 — Computational Effort (`O(n)`)**: Only 61 of 720 submissions touch Problem 3! Recent breakthroughs (`R30-20261217-6bdc22`, `R30-20261218-b6659a`) broke the quadratic barrier for left-to-right automata computing the light-cone apex (`> c N^2` states). **Unconditional lower bounds** on multi-pass/streaming/branching-program/circuit/communication/two-way-automaton/Turing-machine resources for the **center column** `n -> center(n)` (beyond `k+1` steps for `k <= 10`) or **tighter superquadratic / exponential apex state bounds** or **exact transfer to `Rule30Problem3` models** remain wide open and underexplored compared to Problem 1.")
    lines.append("")

    OUT_PATH.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {OUT_PATH} ({OUT_PATH.stat().st_size} bytes, {len(post)} post-kit entries)")


if __name__ == "__main__":
    main()
