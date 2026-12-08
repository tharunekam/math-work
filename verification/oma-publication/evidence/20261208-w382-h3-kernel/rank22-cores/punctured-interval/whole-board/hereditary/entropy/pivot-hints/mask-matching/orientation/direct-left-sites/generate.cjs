"use strict";
const fs = require("node:fs");
const path = require("node:path");
const apply = function(source,fragment){
const start=source.indexOf("def hintedTree (book : HintAlphabet)"),end=source.indexOf("def useHints",start);
if(start<0||end<0)throw Error("physical block missing");
let before=source.slice(start,end),after=before.replace("    let fixed := leftSites e.word\n    let universe := available fixed\n    let lookup := rightRow fixed","    let universe := wordAvailable e.word\n    let lookup := wordRow e.word").replace("    let fixed := leftSites e.word\n    verify (rightRow fixed) e.depth (available fixed) [] ((available fixed).length - 17) tree","    let universe := wordAvailable e.word\n    verify (wordRow e.word) e.depth universe [] (universe.length - 17) tree").replace("simpa [hintedAccepted, result] using ok","simpa [hintedAccepted, result, wordRow_eq, wordAvailable_eq] using ok");
if(after===before||after.includes("let fixed := leftSites e.word")||!after.includes("result, wordRow_eq, wordAvailable_eq"))throw Error("source erasure failed");
return source.slice(0,start)+fragment+"\n"+after+source.slice(end)};
const result = apply(fs.readFileSync(process.argv[2], "utf8"), fs.readFileSync(path.join(__dirname, "DirectSites.leanfrag"), "utf8"));
fs.writeFileSync(process.argv[3], result);
