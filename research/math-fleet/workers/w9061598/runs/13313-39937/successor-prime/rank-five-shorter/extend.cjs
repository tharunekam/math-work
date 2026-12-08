"use strict";
const fs = require("node:fs"), path = require("node:path");
const {collectRows} = require("./directed.cjs");
const {possibleNext} = require("./next.cjs");
const read = p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),"utf8"));
const wide = fs.readFileSync(path.join(__dirname,"../wide-fixed-rank-tail.cjs"),"utf8");
const source = wide.replace("const rFloor=1n<<48n","const rFloor=1n<<52n").split("module.exports")[0];
const {makeWideTail,lowerForPrefix} = Function(source+"\nreturn {makeWideTail,lowerForPrefix}")();

function classifyLate(input, model, deficit, choices) {
    const row = input.row.map(BigInt), start = row.at(-1)+1n;
    let a=4194304n,b=4196191n;
    for (const q of row) { a*=q+1n; b*=q; }
    if (a>=b) return {...input,decision:"overabundant"};
    let lower;
    try { lower=deficit(row,5); }
    catch(err) {
        if(err.message!=="nonpositive deficit")throw err;
        return {...input,decision:"open correction"};
    }
    const atStart=model.bound(row,start).upper;
    if(atStart<lower)return {...input,decision:"excluded",upper:String(atStart),lower:String(lower)};
    let cutPower=51, val;
    while((1n<<BigInt(cutPower))-1n<start)cutPower++;
    for(;cutPower<=82;cutPower++) {
        val=model.bound(row,(1n<<BigInt(cutPower))-1n).upper;
        if(val<lower)break;
    }
    if(cutPower>82)return {...input,decision:"open range",lower:String(lower),upper82:String(val)};
    const forced={i:0,decision:"forced",cutPower,upper:String(val),lower:String(lower)};
    const {i, ...next}=choices(row,forced,model,start,1n<<52n);
    return {...input,decision:"enumerated",cutPower,...next};
}

function first(rows, len) {
    const results=[];
    for(let j=0;j<rows[len].length;j+=128){
        const batch=read("length-"+len+"/next-"+String(j).padStart(4,"0")+".json");
        for(const z of batch.records)for(const q of z.named)results.push({origin:[len,z.i],suffix:[q],row:[...rows[len][z.i].map(String),q]});
    }
    return results;
}
function after(list) {
    return list.flatMap(z=>(z.named||[]).map(q=>({origin:z.origin,suffix:[...z.suffix,q],row:[...z.row,q]})));
}
module.exports={classifyLate,first,after};
if(require.main===module) {
    const [length, stage, start] = process.argv.slice(2).map(Number),rs=collectRows();
    if (![14,15,16].includes(length)||!Number.isInteger(stage)||stage<2||stage>18-length
        ||!Number.isInteger(start)||start<0)throw Error("invalid stage or offset");
    let inputs=first(rs,length);
    for(let level=2;level<stage;level++){
        let z=[];
        for(let j=0;j<inputs.length;j+=64){
            const rec=read("level-"+level+"-"+length+"/range-"+String(j).padStart(4,"0")+".json");
            if(rec.start!==j||rec.end!==Math.min(j+64,inputs.length))throw Error("incomplete prior stage");
            z.push(...rec.records);
        }
        inputs=after(z);
    }
    if(start>=inputs.length)throw Error("offset outside the input");
    const model=makeWideTail({rank:5,minRRoot:2**56});
    const end=Math.min(start+64,inputs.length),records=inputs.slice(start,end).map(v=>classifyLate(v,model,lowerForPrefix,possibleNext));
    console.log(JSON.stringify({length,stage,start,end,total:inputs.length,records},null,2));
}
