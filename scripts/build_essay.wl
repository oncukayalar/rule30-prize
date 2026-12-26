rootDir = DirectoryName[$InputFileName, 2];
SetEnvironment["RULE30PRIZE_KIT" -> FileNameJoin[{rootDir, "Rule30PrizeKit"}]];
If[StringQ[Environment["LEANLINK_PACLET_DIR"]], PacletDirectoryLoad[Environment["LEANLINK_PACLET_DIR"]]];
Get[FileNameJoin[{rootDir, "scripts/MarkdownToNotebook.wl"}], CharacterEncoding -> "UTF-8"];

nbPath = FileNameJoin[{rootDir, "submission/essay.nb"}];
mdPath = FileNameJoin[{rootDir, "submission/essay.md"}];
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
If[replCount =!= 1, Print["ERROR_EXPECTED_EXACTLY_ONE_ICON"]; Exit[1]];

Export[nbPath, nbFixed, "NB"];

nbCheck = Import[nbPath, "NB"];
Print["FILE_BYTES: ", FileByteCount[nbPath]];
Print["HAS_ICON: ", !FreeQ[nbCheck, "IconizedObject"]];
Print["HAS_MSG: ", !FreeQ[nbCheck, Cell[___, "Message", ___]]];
Print["HAS_KERNEL_CHECKED: ", !FreeQ[nbCheck, "KernelChecked"]];
Print["HAS_LEAN_ENV: ", !FreeQ[nbCheck, "LeanEnvironment"]];
Print["EXACT_LINE_COUNT: ", lineCount];
Exit[0];
