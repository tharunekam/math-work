const first=require("./A-skeletons.js")();
const filtered=require("./A-filter.js")(first);
const marked=require("./A-marked.js")(filtered);
console.log(JSON.stringify(marked));
