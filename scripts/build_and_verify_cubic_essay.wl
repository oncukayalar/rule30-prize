rootDir = DirectoryName[$InputFileName, 2];
SetEnvironment["RULE30PRIZE_KIT" -> FileNameJoin[{rootDir, "Rule30PrizeKit"}]];
If[StringQ[Environment["LEANLINK_PACLET_DIR"]], PacletDirectoryLoad[Environment["LEANLINK_PACLET_DIR"]]];
Get[FileNameJoin[{rootDir, "scripts/MarkdownToNotebook.wl"}], CharacterEncoding -> "UTF-8"];

nbPath = FileNameJoin[{rootDir, "submission_cubic/essay.nb"}];
mdPath = FileNameJoin[{rootDir, "submission_cubic/essay.md"}];
leanPath = FileNameJoin[{rootDir, "Rule30PrizeKit/Rule30Submission.lean"}];

t0 = AbsoluteTime[];
res = MarkdownToNotebook[mdPath, nbPath, "UseCache" -> False];
Print["BUILD_SECONDS: ", AbsoluteTime[] - t0];
Print["BUILD_RESULT: ", Head[res], " -> ", res];

(* Fix Wolfram 14.3 FrontEnd`ReparseBoxStructurePacket flattening literal newlines inside IconizedObject string *)
leanSrc = Import[leanPath, "Text", CharacterEncoding -> "UTF-8"];
lineCount = StringCount[leanSrc, "\n"] + If[leanSrc === "" || StringEndsQ[leanSrc, "\n"], 0, 1];
fixedDetails = GridBox[
  {{StyleBox["\"" <> StringReplace[leanSrc, {"\\" -> "\\\\", "\"" -> "\\\""}] <> "\"", ShowStringCharacters -> False, FontFamily -> "Source Code Pro"]}},
  GridBoxAlignment -> {"Columns" -> {{Left}}},
  DefaultBaseStyle -> "Column",
  GridBoxItemSize -> {"Columns" -> {{Automatic}}, "Rows" -> {{Automatic}}}
];
fixedIcon = With[{src = leanSrc},
  InterpretationBox[
    DynamicModuleBox[{Typeset`open = False},
      TemplateBox[{
        "String",
        StyleBox["\"Lean source, " <> ToString[lineCount] <> " lines\"", "IconizedCustomName", StripOnInput -> False],
        fixedDetails,
        Dynamic[Typeset`open]
      }, "IconizedObject"]
    ],
    src,
    SelectWithContents -> True,
    Selectable -> False
  ]
];

nb = Import[nbPath, "NB"];
replCount = 0;
nbFixed = nb /. (InterpretationBox[
    DynamicModuleBox[_, TemplateBox[{"String", _, _, _}, "IconizedObject"]],
    oldStr_String /; StringStartsQ[oldStr, "import Rule30PrizeKit"],
    ___
  ] :> (replCount++; fixedIcon));
Print["ICON_REPLACED_COUNT: ", replCount];
If[replCount =!= 1, Print["ERROR_EXPECTED_EXACTLY_ONE_ICON"]; <|"ok" -> False, "error" -> "replCount"|>,
  Export[nbPath, nbFixed, "NB"];

  Needs["Wolfram`LeanLink`"];
  nbCheck = Import[nbPath, "NB"];
  inputs = Cases[nbCheck, Cell[BoxData[b_], "Input", ___] :> b, Infinity];
  Print["FILE_BYTES: ", FileByteCount[nbPath]];
  Print["INPUT_CELLS: ", Length[inputs]];
  Print["HAS_ICON: ", !FreeQ[nbCheck, "IconizedObject"]];
  Print["HAS_MSG: ", !FreeQ[nbCheck, Cell[___, "Message", ___]]];
  Print["EXACT_LINE_COUNT: ", lineCount];

  leanCell = FirstCase[inputs, b_ /; !FreeQ[b, "LeanImportString"], Missing[]];
  parsed = MakeExpression[leanCell, StandardForm];
  heldStr = FirstCase[parsed, s_String /; StringStartsQ[s, "import Rule30PrizeKit"], Missing[], Infinity];
  exactMatch = (heldStr === leanSrc);
  nlCount = StringCount[heldStr, "\n"];
  Print["EXACT_SOURCE_MATCH: ", exactMatch];
  Print["HELD_STR_NEWLINES: ", nlCount];
  Print["HELD_STR_LEN: ", StringLength[heldStr]];

  $Rule30PrizeKit = Environment["RULE30PRIZE_KIT"];
  ClearAll[rule30Submission];
  t1 = AbsoluteTime[];
  ReleaseHold[parsed];
  Print["FRESH_EVAL_SECONDS: ", AbsoluteTime[] - t1];
  envHead = SymbolName[Head[rule30Submission]];
  Print["ENV_HEAD: ", envHead];
  kc = rule30Submission["Rule30Submission.patt_cubic_non_iterate_factor"]["KernelCheck"];
  kcHead = Head[kc];
  Print["KERNEL_CHECK_HEAD: ", kcHead, " -> ", First[kc, None]];
  tfPatt = ToString[rule30Submission["Rule30Submission.patt_cubic_non_iterate_factor"]["TypeForm"]];
  noDagger = StringFreeQ[tfPatt, "\[Cross]"] && StringFreeQ[tfPatt, FromCharacterCode[10013]];
  Print["PATT_TYPEFORM_SAMPLE: ", StringTake[tfPatt, UpTo[200]]];
  Print["NO_DAGGER: ", noDagger];
  allOk = exactMatch && nlCount > 1000 && FreeQ[nbCheck, Cell[___, "Message", ___]] && envHead === "LeanEnvironment" && kcHead === Success && noDagger;
  Print["ALL_OK: ", allOk];
  <|"ok" -> allOk, "lines" -> lineCount, "newlines" -> nlCount, "bytes" -> FileByteCount[nbPath], "kc" -> kcHead|>
]
