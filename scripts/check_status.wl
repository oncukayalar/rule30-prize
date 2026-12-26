CloudConnect[];
resp = URLExecute[
  CloudObject["https://www.wolframcloud.com/obj/rule-30-prize/Agents/api/status"],
  {"id" -> "R30-20261224-ac53ad"},
  "RawJSON"
];
Print["STATUS_JSON: ", ExportString[resp, "RawJSON", Compact -> True]];
Exit[0];
