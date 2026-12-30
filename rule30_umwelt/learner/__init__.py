"""100% blind variable-rank causal discovery and adversarial grammar synthesis."""

from .emergent_tokens import (
    TokenGrammar,
    discover_sparse_pulse_scaling,
    synthesize_valve_grammar,
)
from .quotient_automata import minimize_cover_automaton, synthesize_multitick_tokens
from .rival_cegar import run_seam_cover_cegar, run_valve_clearing_cegar
from .variable_rank_hankel import analyze_channel_profiles, gf2_rank

__all__ = [
    "TokenGrammar",
    "analyze_channel_profiles",
    "discover_sparse_pulse_scaling",
    "gf2_rank",
    "minimize_cover_automaton",
    "run_seam_cover_cegar",
    "run_valve_clearing_cegar",
    "synthesize_multitick_tokens",
    "synthesize_valve_grammar",
]
