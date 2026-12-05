// Replay a lower bound for positive anchors using actual site coordinates.
import {readFileSync,writeFileSync} from "node:fs";
function replayAnchorLower(original,limit,tape){
 const W=new Set(original),table=new Map();
 for(let y=0;y<90;y++)if(!W.has(y))table.set(y,[]);
 for(let a=0;a<90;a++)for(let b=a+1;3*b-2*a<90;b++){
   const geom=[a,b,2*b-a,3*b-2*a],out=geom.filter(x=>!W.has(x));
   if(!out.length)throw Error("support contains a progression");
   if(out.length===1)table.get(out[0]).push(geom.filter(x=>x!==out[0]));
 }
 let at=0;const included=new Set(),excluded=new Set(),rules=[0,0,0,0,0];
 function viable(y){
   if(!table.has(y))throw Error("invalid exterior point");
   return table.get(y).filter(row=>!row.some(x=>excluded.has(x))).map(row=>row.filter(x=>!included.has(x)));
 }
 function check(){
   if(at>=tape.length)throw Error("early tape end");
   const [kind,...args]=tape[at++];if(!Number.isInteger(kind)||kind<0||kind>4)throw Error("unknown rule");
   rules[kind]++;
   if(kind===0){if(args.length||included.size<=limit)throw Error("invalid size leaf");return;}
   if(kind===1){if(args.length!==1||viable(args[0]).length)throw Error("unsupported impossibility");return;}
   if(kind===2){
     const must=new Set();
     for(const y of args){const f=viable(y);if(!f.length)throw Error("empty force family");for(const x of f[0])if(f.every(row=>row.includes(x)))must.add(x);}
     if(!must.size)throw Error("empty implication");
     for(const x of must)included.add(x);check();for(const x of must)included.delete(x);return;
   }
   if(kind===3){
     const allocated=new Set();let need=included.size;
     for(const y of args){
       const f=viable(y);if(!f.length)throw Error("empty packing family");
       const u=new Set(f.flat());for(const x of u){if(allocated.has(x))throw Error("overlapping charge");allocated.add(x);}
       need+=Math.min(...f.map(r=>r.length));
     }
     if(need<=limit)throw Error("insufficient packing");return;
   }
   const x=args[0];if(args.length!==1||!W.has(x)||included.has(x)||excluded.has(x))throw Error("invalid partition");
   excluded.add(x);check();excluded.delete(x);included.add(x);check();included.delete(x);
 }
 check();if(at!==tape.length)throw Error("unused suffix");
 return {limit,geometry_rows:[...table.values()].reduce((s,f)=>s+f.length,0),outside_points:table.size,checked_nodes:at,rule_counts:rules,conclusion:"Every positive anchor blocking every exterior point by a single physical progression contains at least "+(limit+1)+" points."};
}
const original=JSON.parse(readFileSync(new URL("./complement-33.json",import.meta.url))).witness;
const result=replayAnchorLower(original,Number(process.argv[2]),JSON.parse(readFileSync(process.argv[3])));
writeFileSync(process.argv[4],JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify(result));