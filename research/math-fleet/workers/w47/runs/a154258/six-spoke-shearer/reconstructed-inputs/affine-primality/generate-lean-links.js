"use strict";
const fs = require("node:fs"), path = require("node:path");
function transcript(row) {
  const [n,q,a,b,x,y] = [row.n,row.q,row.a,row.b,row.x,row.y].map(BigInt);
  const mod = value => (value%n+n)%n;
  function inverse(d) {
    let oldR=n, r=mod(d), oldS=0n, s=1n;
    while (r) {
      const quotient=oldR/r;
      [oldR,r]=[r,oldR%r];
      [oldS,s]=[s,oldS-quotient*s];
    }
    if(oldR!==1n)throw Error("nonunit denominator");
    const u=mod(oldS);
    if(mod(d*u)!==1n)throw Error("incorrect inverse");
    return u;
  }
  const inverses=[];
  function add(P,Q) {
    if (P===null) return Q;
    if (Q===null) return P;
    const [xx,yy]=P,[xx2,yy2]=Q;
    if(xx===xx2 && mod(yy+yy2)===0n)return null;
    if(xx===xx2 && yy!==yy2)throw Error("inconsistent residue pair");
    const isDouble=xx===xx2;
    const inv=inverse(isDouble?2n*yy:xx2-xx);
    inverses.push(String(inv));
    const slope=mod((isDouble?3n*xx*xx+a:yy2-yy)*inv);
    const X=mod(slope*slope-xx-xx2),Y=mod(slope*(xx-X)-yy);
    if(mod(Y*Y-X*X*X-a*X-b)!==0n)throw Error("off-curve point");
    return [X,Y];
  }
  if(mod(y*y-x*x*x-a*x-b)!==0n||(q-1n)**2n<=4n*n)throw Error("invalid root");
  let acc=null;
  for(const bit of q.toString(2)){
    acc=add(acc,acc);
    if(bit==="1")acc=add(acc,[x,y]);
  }
  if(acc!==null)throw Error("nonzero scalar product");
  return {inverses,disc:String(inverse(4n*a*a*a+27n*b*b))};
}
function generate(data,emit,requestedPrefix) {
  const digits=data.prime.length,prefix=requestedPrefix || "Prime"+digits;
  if (!/^[A-Za-z][A-Za-z0-9_]*$/.test(prefix)) throw Error("Invalid Lean module prefix");
  const header="set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n";
  let prev=prefix+"Base",subject=data.leaf, inverseCount=0,bytes=0;
  function output(name,src){bytes+=src.length;emit(name+".lean",src);}
  output(prev,"import ElementaryECReplay\n\n"+header+"\nnamespace A154258."+prefix+"\n\ntheorem leaf : Nat.Prime "+subject+" := by norm_num1\n\nend A154258."+prefix+"\n");
  let theorem="leaf",i=0;
  for(const row of [...data.links].reverse()){
    if(subject!==row.q)throw Error("chain discontinuity");
    const {inverses,disc}=transcript(row),parts=[];
    for(let k=0;k<inverses.length;k+=32)parts.push("["+inverses.slice(k,k+32).join(",\n    ")+"]");
    const id=String(++i).padStart(3,"0"),name=prefix+"Step"+id,newThm="step"+id;
    const ws="ws"+id;
    const src="import "+prev+"\n\n"+header+"\nnamespace A154258."+prefix+"\n\n"+
      "private def "+ws+" : List Nat := List.flatten [\n  "+parts.join(",\n  ")+"\n]\n\n"+
      "theorem "+newThm+" : Nat.Prime "+row.n+" :=\n  @Hex.ECPP.natPrime_of_elementaryStep\n"+
      [row.n,row.q,row.a,row.b,row.x,row.y,disc,ws,theorem].map(v=>"    "+v).join("\n")+"\n    (by decide +kernel)\n\nend A154258."+prefix+"\n";
    output(name,src);prev=name;theorem=newThm;subject=row.n;inverseCount+=inverses.length;
  }
  if(subject!==data.prime)throw Error("wrong certificate subject");
  return {digits,finalModule:prev,finalTheorem:"A154258."+prefix+"."+theorem,inverseCount,sourceBytes:bytes};
}

if(require.main===module){
 const [input,outdir]=process.argv.slice(2);
 fs.mkdirSync(outdir,{recursive:true});
 const info=generate(JSON.parse(fs.readFileSync(input,"utf8")),(name,s)=>fs.writeFileSync(path.join(outdir,name),s));
 console.log(JSON.stringify(info));
}
module.exports={transcript,generate};
