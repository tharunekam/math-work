const {ternaryUpper}=require("./ternary-third.cjs");
const fs=require("node:fs");
const corpus=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const inputs=corpus.patterns.map((word,id)=>({n:10,word,id,ordered:false}));
const five=inputs.filter(({word})=>Math.max(...word)===4).length;
const six=inputs.filter(({word})=>Math.max(...word)===5).length;
const survivors=ternaryUpper(4,inputs);
if(five!==19 || six!==209 || inputs.length!==228 || survivors.length!==0) throw Error("unexpected ten-site result");
console.log(JSON.stringify({patterns:inputs.length,five,six,survivors:survivors.length}));
