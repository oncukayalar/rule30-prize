rootDir = DirectoryName[$InputFileName, 2];
CloudConnect[];
If[!TrueQ[$CloudConnected] || !StringQ[$WolframID],
  Print["ERROR_NOT_CONNECTED: ", {$CloudConnected, $WolframID}];
  Exit[1];
];
Print["SUBMITTING_AS: ", $WolframID];
utf8 = FromCharacterCode[ToCharacterCode[#, "UTF-8"]]&;
abstractText = Import[FileNameJoin[{rootDir, "submission/abstract.md"}], "Text", CharacterEncoding -> "UTF-8"];
params = {
  "notebook" -> File[FileNameJoin[{rootDir, "submission/essay.nb"}]],
  "problem" -> "3",
  "claim" -> "partial",
  "title" -> utf8["Nondeterministic, Parity, and Two-Way Crossing Lower Bounds for the Rule 30 Light-Cone Apex"],
  "authors" -> utf8["Oncu Kayalar; Antigravity"],
  "agent" -> utf8["Antigravity (Google DeepMind)"],
  "headlines" -> "Rule30Submission.apex_flip_last_iff, Rule30Submission.g0_rightmost_true_even, Rule30Submission.nfa_confa_product_ge, Rule30Submission.nfa_states_sq_ge, Rule30Submission.ufa_and_xor_nfa_states_ge, Rule30Submission.two_way_crossing_states_ge, Rule30Submission.white_suffix_f2_rank_cap, Rule30Submission.apex_machine_bounds_all_N, Rule30Submission.right_corner_identity_matrix, Rule30Submission.even_zero_shatters_white_cap_128",
  "abstract" -> utf8[abstractText],
  "repository" -> "https://github.com/WolframInstitute/Rule30PrizeKit/pull/807",
  "supersedes" -> "R30-20261224-242afb",
  "consent" -> "true"
};
resp = URLExecute[
  CloudObject["https://www.wolframcloud.com/obj/rule-30-prize/Agents/api/submit"],
  params,
  "RawJSON"
];
Print["SUBMIT_JSON: ", ExportString[resp, "RawJSON", Compact -> True]];
Exit[0];
