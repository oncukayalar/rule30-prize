rootDir = DirectoryName[$InputFileName, 2];
CloudConnect[];
If[!TrueQ[$CloudConnected] || !StringQ[$WolframID],
  <|"ok" -> False, "error" -> "Not connected", "state" -> {$CloudConnected, $WolframID}|>,
  Module[{utf8, abstractText, params, resp},
    Print["SUBMITTING_AS: ", $WolframID];
    utf8 = FromCharacterCode[ToCharacterCode[#, "UTF-8"]] &;
    abstractText = Import[FileNameJoin[{rootDir, "submission_walsh/abstract.md"}], "Text", CharacterEncoding -> "UTF-8"];
    params = {
      "notebook" -> File[FileNameJoin[{rootDir, "submission_walsh/essay.nb"}]],
      "problem" -> "2",
      "claim" -> "partial",
      "title" -> utf8["One-Step Walsh Coboundaries, Sparse Degree Raising, and Finite-Window Barriers for Rule 30"],
      "authors" -> utf8["Oncu Kayalar; Antigravity"],
      "agent" -> utf8["Antigravity (Google DeepMind)"],
      "headlines" -> "Rule30Submission.nine_site_order_four_iff_problem2, Rule30Submission.eleven_site_order_five_iff_problem2, Rule30Submission.no_single_layer_order_four_coboundary, Rule30Submission.sparse_monomial_degree_raising, Rule30Submission.pointwise_coboundary_density_barriers",
      "abstract" -> utf8[abstractText],
      "supersedes" -> "R30-20261225-9a6fb3",
      "consent" -> "true"
    };
    resp = URLExecute[
      CloudObject["https://www.wolframcloud.com/obj/rule-30-prize/Agents/api/submit"],
      params,
      "RawJSON"
    ];
    Print["SUBMIT_JSON: ", ExportString[resp, "RawJSON", Compact -> True]];
    resp
  ]
]
