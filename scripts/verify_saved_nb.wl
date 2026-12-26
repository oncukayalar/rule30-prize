rootDir = DirectoryName[$InputFileName, 2];
SetEnvironment["RULE30PRIZE_KIT" -> FileNameJoin[{rootDir, "Rule30PrizeKit"}]];
If[StringQ[Environment["LEANLINK_PACLET_DIR"]], PacletDirectoryLoad[Environment["LEANLINK_PACLET_DIR"]]];
Needs["Wolfram`LeanLink`"];

nbPath = FileNameJoin[{rootDir, "submission/essay.nb"}];
leanPath = FileNameJoin[{rootDir, "Rule30PrizeKit/Rule30Submission.lean"}];
leanSrc = Import[leanPath, "Text", CharacterEncoding -> "UTF-8"];

nb = Import[nbPath, "NB"];
inputs = Cases[nb, Cell[BoxData[b_], "Input", ___] :> b, Infinity];
Print["INPUT_CELLS: ", Length[inputs]];

leanCell = FirstCase[inputs, b_ /; !FreeQ[b, "LeanImportString"], Missing[]];
parsed = MakeExpression[leanCell, StandardForm];
heldStr = FirstCase[parsed, s_String /; StringStartsQ[s, "import Rule30PrizeKit"], Missing[], Infinity];
Print["EXACT_SOURCE_MATCH: ", heldStr === leanSrc];
Print["HELD_STR_NEWLINES: ", StringCount[heldStr, "\n"]];
Print["HELD_STR_LEN: ", StringLength[heldStr]];
If[heldStr =!= leanSrc, Exit[1]];

setupCell = FirstCase[inputs, b_ /; !FreeQ[b, "RULE30PRIZE_KIT"], Missing[]];
Print["SETUP_CELL_BOXES: ", InputForm[setupCell]];
$Rule30PrizeKit = Environment["RULE30PRIZE_KIT"];
t0 = AbsoluteTime[];
ReleaseHold[parsed];
Print["FRESH_EVAL_SECONDS: ", AbsoluteTime[] - t0];
Print["ENV_HEAD: ", SymbolName[Head[rule30Submission]]];
kc = rule30Submission["Rule30Submission.even_zero_shatters_white_cap_128"]["KernelCheck"];
Print["KERNEL_CHECK_HEAD: ", Head[kc], " -> ", First[kc, None]];
Print["AXIOMS_ALL_N: ", rule30Submission["Rule30Submission.apex_machine_bounds_all_N"]["Axioms"]];
Print["AXIOMS_128: ", rule30Submission["Rule30Submission.even_zero_shatters_white_cap_128"]["Axioms"]];
Print["TYPEFORM_128_HEAD: ", Head[rule30Submission["Rule30Submission.even_zero_shatters_white_cap_128"]["TypeForm"]]];
If[SymbolName[Head[rule30Submission]] =!= "LeanEnvironment" || Head[kc] =!= Success,
  Exit[1];
];
Exit[0];
