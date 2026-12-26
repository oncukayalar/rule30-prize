rootDir = DirectoryName[$InputFileName, 2];
(* Exploration script for Rule 30 light-cone apex machine models *)
SetEnvironment["RULE30PRIZE_KIT" -> FileNameJoin[{rootDir, "Rule30PrizeKit"}]];

r30Step[row_List] := Table[BitXor[row[[i]], BitOr[row[[i + 1]], row[[i + 2]]]], {i, Length[row] - 2}];
r30Apex[row_List] := First[NestWhile[r30Step, row, Length[#] > 1 &]];
r30Delta[w_List] := BitXor[r30Apex[Append[w, 0]], r30Apex[Append[w, 1]]];

caStep[ruleNum_Integer][row_List] := CellularAutomaton[ruleNum, row, 1][[2, 2 ;; -2]];
caApex[ruleNum_Integer][row_List] := First[NestWhile[caStep[ruleNum], row, Length[#] > 1 &]];

(* Verify r30Apex matches CellularAutomaton[30, ...] *)
Print["r30Apex matches CA[30]: ",
  And @@ Table[
    With[{w = RandomInteger[{0, 1}, 2 t + 1]},
      r30Apex[w] === caApex[30][w]],
    {t, 1, 8}]
];

(* 1. Left-to-right Myhill-Nerode classes on {0,1}^k vs white-suffix trace counts *)
l2rClasses[k_] := Module[{prefixes, rLens, suffixes, classes},
  prefixes = Tuples[{0, 1}, k];
  rLens = Range[If[EvenQ[k], 1, 0], k + 1, 2];
  suffixes = Flatten[Table[Tuples[{0, 1}, r], {r, rLens}], 1];
  classes = {prefixes};
  Do[
    classes = Flatten[
      Map[Function[cl,
        If[Length[cl] <= 1, {cl},
          Values[GroupBy[cl, r30Apex[Join[#, s]] &]]]],
        classes],
      1];
    If[Length[classes] == 2^k, Break[]],
    {s, suffixes}
  ];
  Length[classes]
];

whiteTraceClasses[k_] := Module[{prefixes, dMax, suffixes},
  prefixes = Tuples[{0, 1}, k];
  dMax = Floor[k/2];
  suffixes = Table[ConstantArray[0, If[EvenQ[k], 2 d + 1, 2 d]], {d, 0, dMax}];
  Length[Union[Table[Table[r30Apex[Join[L, s]], {s, suffixes}], {L, prefixes}]]]
];

whiteTraceClassesAll[k_] := Module[{prefixes, suffixes},
  prefixes = Tuples[{0, 1}, k];
  suffixes = Table[ConstantArray[0, If[EvenQ[k], 2 d + 1, 2 d]], {d, 0, k}];
  Length[Union[Table[Table[r30Apex[Join[L, s]], {s, suffixes}], {L, prefixes}]]]
];

Print["--- Left-to-right full vs white-suffix classes ---"];
Do[
  Print["k=", k, " (2^k=", 2^k, "): full=", l2rClasses[k],
    ", white(<=2k+1)=", whiteTraceClasses[k],
    ", white(<=3k+1)=", whiteTraceClassesAll[k]],
  {k, 1, 8}
];

(* 2. Compare Rule 30 vs Rules 90, 150, 210: rank over F2 of eastern derivative matrix Delta_S(L) *)
f2Rank[mat_List] := MatrixRank[mat, Modulus -> 2];

Print["--- Eastern derivative matrix F2 rank (L in {0,1}^(2r), S in {0,1}^(2r)) ---"];
Do[
  Module[{Ls, Ss, ap, dm},
    Ls = Tuples[{0, 1}, 2 r];
    Ss = Tuples[{0, 1}, 2 r];
    Do[
      ap = caApex[rule];
      dm = Table[BitXor[ap[Join[L, S, {0}]], ap[Join[L, S, {1}]]], {L, Ls}, {S, Ss}];
      Print["r=", r, " rule=", rule, ": dim=", Length[Ls], "x", Length[Ss],
        ", F2-rank(Delta)=", f2Rank[dm]],
      {rule, {30, 90, 150, 210}}
    ]
  ],
  {r, 1, 3}
];

(* Also compare white-suffix F2 rank for Rule 30 vs Rules 90, 150, 210 at r=4, max d=4 *)
Print["--- Full white-suffix apex matrix F2 rank (L in {0,1}^(2r), d=0..D) ---"];
Do[
  Module[{Ls, Ss, ap, am},
    Ls = Tuples[{0, 1}, 2 r];
    Ss = Table[ConstantArray[0, 2 d + 1], {d, 0, r}];
    Do[
      ap = caApex[rule];
      am = Table[ap[Join[L, S]], {L, Ls}, {S, Ss}];
      Print["r=", r, " D=", r, " rule=", rule, ": dim=", Length[Ls], "x", Length[Ss],
        ", F2-rank(white apex)=", f2Rank[am]],
      {rule, {30, 90, 150, 210}}
    ]
  ],
  {r, 2, 4}
];

(* 3. Verify lift00 triangular matrix for r = 6 *)
lift00[w_List] := Module[{res = {0, 0}},
  Do[PrependTo[res, BitXor[bit, BitOr[res[[1]], res[[2]]]]], {bit, Reverse[w]}];
  res
];
r = 6;
u0 = Join[ConstantArray[1, 2 r - 1], {0}];
Ls = Table[Take[Nest[lift00, u0, m], 2 r], {m, 0, r - 1}];
matTri = Table[r30Delta[Join[Ls[[m + 1]], ConstantArray[0, 2 j]]], {m, 0, r - 1}, {j, 0, r - 1}];
Print["lift00 triangular matrix r=6 (rank=", f2Rank[matTri], "): ", matTri];

(* 4. Verify all 128 witnesses from witnesses128.json form an exact 128x128 identity matrix! *)
makeG0[ev_List] := Fold[
  Function[{w, a}, Join[{a, r30Apex[Prepend[w, 0]]}, w]],
  {},
  Reverse[ev]
];
evenZeroPrefix[r0_Integer, S_List] := Take[
  Nest[Function[w, Join[{0, r30Apex[Prepend[w, 0]]}, w]], S, r0],
  2 r0
];

data = Import[FileNameJoin[{rootDir, "scripts/witnesses128.json"}], "RawJSON"];
r7 = 7;
Ss = makeG0 /@ Lookup[data, "ev"];
L7s = evenZeroPrefix[r7, #] & /@ Ss;
mat128 = Table[r30Delta[Join[L7s[[i]], Ss[[j]]]], {i, 128}, {j, 128}];
Print["128x128 identity matrix check: ", mat128 === IdentityMatrix[128]];
Print["Max witness length: ", Max[Length /@ Ss], " (max d=", Max[Length /@ Ss]/2, ", N=", r7 + Max[Length /@ Ss]/2, ")"];
Print["White-suffix cap at cut 2r=14, N=19: ", 19 - 7 + 1];
Print["All-white-suffixes count across all cuts at N=19: ", 19 + 1];
Print["Prior a7bb4f N^2/8 at N=19: ", N[19^2 / 8]];
