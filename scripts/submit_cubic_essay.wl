rootDir = DirectoryName[$InputFileName, 2];
CloudConnect[];
If[!TrueQ[$CloudConnected] || !StringQ[$WolframID],
  <|"ok" -> False, "error" -> "Not connected", "state" -> {$CloudConnected, $WolframID}|>,
  Module[{utf8, abstractText, params, resp},
    Print["SUBMITTING_AS: ", $WolframID];
    utf8 = FromCharacterCode[ToCharacterCode[#, "UTF-8"]] &;
    abstractText = Import[FileNameJoin[{rootDir, "submission_cubic/abstract.md"}], "Text", CharacterEncoding -> "UTF-8"];
    params = {
      "notebook" -> File[FileNameJoin[{rootDir, "submission_cubic/essay.nb"}]],
      "problem" -> "3",
      "claim" -> "partial",
      "title" -> utf8["Cubic Reversible Factors, Sharpness of Quadratic Left-Closing, and Iterate Degrees for Rule 30"],
      "authors" -> utf8["Oncu Kayalar; Antigravity"],
      "agent" -> utf8["Antigravity (Google DeepMind)"],
      "headlines" -> "Rule30Submission.reversible_is_local_factor, Rule30Submission.reversible_comp_local_factor, Rule30Submission.patt_involutive_shift, Rule30Submission.patt_cubic_non_iterate_factor, Rule30Submission.quadratic_left_closing_not_cubic, Rule30Submission.evol_two_exact_degree_three, Rule30Submission.evol_three_not_degree_four",
      "abstract" -> utf8[abstractText],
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
