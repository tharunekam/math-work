"use strict";

const fs=require("node:fs");
const {product,signRows}=require("./frozen-raw-search");

function extensions(rows,degree) {
  const signs=signRows(rows,degree-1);
  const drift=product(signs,degree)[degree];
  const active=Array.from({length:9},(_,i)=>i+1).filter(k=>degree%k===0);
  const result=[];
  for(let mask=0;mask<2**active.length;++mask){
    const next=rows.slice();
    let value=drift;
    for(const [i,k] of active.entries()){
      const sign=(mask>>i)&1?-1:1;
      value+=sign;
      next[k-1]+=sign===1?"+":"-";
    }
    if(Math.abs(value)<=1)result.push(next);
  }
  return result;
}

if(require.main===module){
  const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
  let paths=[input.rows];
  const degrees=[];
  for(let degree=133;degree<=136;++degree){
    paths=paths.flatMap(rows=>extensions(rows,degree));
    degrees.push({degree,count:paths.length,first:degree===135?paths[0]:undefined});
  }
  console.log(JSON.stringify(degrees));
}
module.exports={extensions};
