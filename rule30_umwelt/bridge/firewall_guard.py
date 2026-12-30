"""AST and token scanner verifying zero human Rule 30 math leaks into learner/."""

from __future__ import annotations

import ast
from pathlib import Path
import re

BANNED_TERMS: tuple[str, ...] = (
    "rule30",
    "rule_30",
    "rule210",
    "rule_210",
    "rule90",
    "rule_90",
    "rule150",
    "rule180",
    "wolfram",
    "walsh",
    "fourier",
    "fwht",
    "hadamard",
    "anf",
    "boolean_deriv",
    "christol",
    "cartier",
    "mahler",
    "lucas",
    "coboundary",
    "perron",
    "collatz",
    "wielandt",
    "debruijn",
    "de_bruijn",
    "ing0",
    "makeg0",
    "apex",
    "twocol",
    "0x1e",
)

_BANNED_RE = re.compile(
    r"(?<![A-Za-z0-9])(" + "|".join(re.escape(t) for t in BANNED_TERMS) + r")(?![A-Za-z0-9])",
    re.IGNORECASE,
)
_BANNED_SUBSTR_RE = re.compile(
    r"(rule30|rule210|rule90|rule150|rule180|wolfram|walsh|fourier|fwht|hadamard|"
    r"christol|cartier|mahler|coboundary|perron|collatz|wielandt|debruijn|ing0|makeg0|twocol)",
    re.IGNORECASE,
)


def assert_zero_rule30_math_leakage(learner_path: Path | None = None) -> dict[str, object]:
    """Scan every Python source file under learner/ for human math or bridge-internal leaks."""
    if learner_path is None:
        learner_path = Path(__file__).resolve().parents[1] / "learner"
    files = sorted(learner_path.rglob("*.py"))
    if not files:
        raise AssertionError(f"No learner Python files found under {learner_path}")

    violations: list[dict[str, object]] = []
    for path in files:
        src = path.read_text(encoding="utf-8")
        for lineno, line in enumerate(src.splitlines(), 1):
            m = _BANNED_RE.search(line) or _BANNED_SUBSTR_RE.search(line)
            if m:
                violations.append(
                    {
                        "file": str(path.name),
                        "line": lineno,
                        "token": m.group(0),
                    }
                )
        tree = ast.parse(src, filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.ImportFrom):
                mod = node.module or ""
                if "narrator" in mod or "causal_chamber" in mod or "verify" in mod:
                    violations.append(
                        {
                            "file": str(path.name),
                            "line": node.lineno,
                            "token": f"forbidden_import:{mod}",
                        }
                    )
                for alias in node.names:
                    if alias.name.startswith("_"):
                        violations.append(
                            {
                                "file": str(path.name),
                                "line": node.lineno,
                                "token": f"private_import:{alias.name}",
                            }
                        )
            elif isinstance(node, ast.Import):
                for alias in node.names:
                    if "narrator" in alias.name or "causal_chamber" in alias.name or "verify" in alias.name:
                        violations.append(
                            {
                                "file": str(path.name),
                                "line": node.lineno,
                                "token": f"forbidden_import:{alias.name}",
                            }
                        )

    if violations:
        raise AssertionError(f"Firewall 1 leakage detected: {violations}")
    return {
        "files_scanned": len(files),
        "banned_terms_checked": len(BANNED_TERMS),
        "violations": 0,
        "status": "PASS",
    }
