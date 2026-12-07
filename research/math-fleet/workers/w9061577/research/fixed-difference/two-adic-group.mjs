import {readFileSync} from "node:fs";
import {ball,val,curveChart,ellipticAdd,sourceAt} from "./two-adic-cyclic.mjs";

function runGroup(n,r,j,z,G,T,maxK=7,cap=120000) {
 const E=curveChart(n,r,j,z),gens=G.map(p=>p.map(ball)),tors=T.map(p=>p.length?p.map(ball):null);
 if(!tors.some(p=>p===null))throw Error("missing torsion identity");
 function multiples(P){const cache=new Map([[0,null],[1,P]]);return function m(k){if(cache.has(k))return cache.get(k);const q=m(Math.floor(k/2)),qq=ellipticAdd(E,q,q,true),v=k%2?ellipticAdd(E,qq,P):qq;cache.set(k,v);return v;};}
 const mults=gens.map(multiples),per=mults.map(f=>{for(let i=1;i<=256;i++){const P=f(i);if(P[0].c && P[1].c && P[0].s<=-2 && -P[0].s%2===0 && 3*P[0].s===2*P[1].s)return i;}throw Error("no initial formal period");});
 const history=[];
 for(let k=1;k<=maxK;k++){
   for(let i=0;i<per.length;i++){let P=mults[i](per[i]);while(!P[0].c || !P[1].c || P[0].s> -2*k || P[1].s> -3*k || 3*P[0].s!==2*P[1].s){per[i]*=2;if(per[i]>65536)throw Error("lost formal period");P=mults[i](per[i]);}}
   const total=per.reduce((v,w)=>v*w,tors.length);
   if(total>cap)break;
   let yes=0,no=0,ambiguous=0;const examples=[];
   function visit(i,P,coeffs){
     if(i<mults.length){for(let c=0;c<per[i];c++)visit(i+1,ellipticAdd(E,P,mults[i](c)),[...coeffs,c]);return;}
     for(let u=0;u<tors.length;u++){
       let balls;try{balls=sourceAt(E,ellipticAdd(E,P,tors[u]),k);}catch(e){if(e.message!=="indeterminate denominator")throw e;}
       const par=balls?.map(x=>x.p>=1?val(x)===0:null);
       if(par?.includes(false)){no++;continue;}
       if(par?.every(t=>t===true)){yes++;if(examples.length<4)examples.push([coeffs,u]);continue;}
       ambiguous++;
     }
   }
   visit(0,null,[]);
   const row={k,periods:[...per],yes,no,ambiguous,examples};
   if(yes+no+ambiguous!==total)throw Error("missing coefficient coset");
   history.push(row);
   if(!ambiguous)break;
 }
 return {n,r,history};
}

const charts=new Map([
 ["4/4",[-107,135]],["8/1",[-4,7]],["8782/84",[12,-67]],
 ["8782/102",[[-534n,5n],[1052n,5n]]],["8782/154",[[-1721n,11n],[3423n,11n]]],["8782/1274",[1024,-2297]]
]);
const input=readFileSync(process.argv[2]||0,"utf8").split(/\r?\n/);
let seen=0;
for(const raw of input){
 const line=raw.trim();if(!line.startsWith('["mw-data",'))continue;
 const [tag,n,r,lower,upper,c2,B,full,G,T]=JSON.parse(line),chart=charts.get(n+"/"+r);
 if(!chart)throw Error("unknown seed");
 let remaining=30*c2;
 for(let p=2;p<B;p++)while(remaining%p===0)remaining/=p;
 if(remaining!==1 || (full && G.length!==upper))throw Error("insufficient saturation receipt");
 const out=runGroup(n,r,...chart,G,T),last=out.history.at(-1);
 const closed=!!(full && last && !last.ambiguous && !last.yes);
 console.log(JSON.stringify({tag,n,r,rank:[lower,upper],full:!!full,integralFiberExcluded:closed,...out}));seen++;
}
if(!seen)throw Error("no mw-data JSON records");
