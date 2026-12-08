import {unitChart} from "./one-norm-twenty.mjs";
const mod=x=>(x%5+5)%5;
function norm(a,b){
 const x=a%5-b%5,y=(a/5|0)-(b/5|0);
 return mod(x*x+x*y+y*y);
}
function markedSupports(n){
 const core=unitChart(n),hist={},exceptions=[];
 for(const {holes} of core.records){
  const U=Array.from({length:25},(_,i)=>i).filter(x=>!holes.includes(x));
  const triples=[],pairs=[];
  for(const x of U){
   const N=U.filter(y=>norm(x,y)===1);
   if(N.length===0)triples.push(x);
   if(N.length<2){pairs.push(x);continue;}
   if(N.length===2){const [u,v]=N;
    if(mod(u%5+v%5-2*(x%5))===0&&mod((u/5|0)+(v/5|0)-2*(x/5|0))===0)pairs.push(x);
   }
  }
  hist[pairs.length]=(hist[pairs.length]||0)+1;
  if(pairs.length||triples.length)exceptions.push({holes,pairs,triples});
 }
 return {n,sets:core.sets,orbits:core.reps,candidates:core.records.length,hist,exceptions};
}
const out=[18,19].map(markedSupports);
if(out[0].candidates!==121||out[1].candidates!==10||out[0].hist[2]!==1||out[1].hist[0]!==10||
 out.some(row=>row.exceptions.some(x=>x.triples.length||x.pairs.length>2)))throw Error('marked support changed');
console.log(JSON.stringify(out,null,2));
