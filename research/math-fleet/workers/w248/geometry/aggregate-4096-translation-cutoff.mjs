function mergeTranslationCircle(shards,threshold){
 const m=shards[0].m,cut=shards[0].cut,digits="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz%&*+@",keys=["pos","neg","rot"],decode=c=>c==="~"?255:digits.indexOf(c),data=Object.fromEntries(keys.map(k=>[k,Array(m).fill(255)]));let pairs=0,matrices=0,accepted=0;
 for(const [i,s] of shards.entries()){if(s.m!==m||s.cut!==cut||s.lanes!==shards.length||s.lane!==i)throw Error("lane identity");pairs+=s.pairs;matrices+=s.matrices;accepted+=s.accepted;for(const k of keys){if(s[k].length!==m)throw Error("wrong circle length");for(let i=0;i<m;i++){const d=decode(s[k][i]);if(d<0)throw Error("distance code");data[k][i]=Math.min(data[k][i],d);}}}
 const boundedSizes=Object.fromEntries(keys.map(k=>[k,data[k].filter(d=>d<255).length]));
 for(let j=0;j<m;j++){const a=Math.min(j,m-j),d=data.pos[j],v=data.neg[j],y=data.rot[j],vx=d===255?255:d+(a<threshold?2:0),yx=d===255?255:d+(a<threshold?1:-1);if((vx<=cut?vx:255)!==v||(yx<cut?yx:255)!==y)throw Error("independent rotating, sign or parity class mismatch");}
 const intervals=[];for(let k=0;k<m;k++){let u=data.pos[k];if(u<255){intervals.push([u,u]);continue;}
 let d0=cut+1;if((d0-k)%2!==0)d0++;
 let hi=Math.min(k,m-k);for(let t=1;t<hi;t++){const l=data.pos[(k-t+m)%m],r=data.pos[(k+t)%m];if(l!==255||r!==255)hi=Math.min(hi,t+Math.min(l,r));}
 if(d0>hi)throw Error("distance lower > upper");intervals.push([d0,hi]);}
 const hist={},unresolved=[],pos=intervals.map(([d,h],k)=>{hist[`${d}-${h}`]=(hist[`${d}-${h}`]??0)+1;if(d!==h)unresolved.push(k);return d===h?d:null;});
 if(!unresolved.length){data.pos=pos;data.neg=pos.map((d,k)=>d+(Math.min(k,m-k)<threshold?2:0));data.rot=pos.map((d,k)=>d+(Math.min(k,m-k)<threshold?1:-1));}
 function summary(vals){const h={};for(const d of vals)h[d]=(h[d]??0)+1;return h;}
 const maxima=[];if(!unresolved.length)for(let k=0;k<m;k++){if(data.pos[(k-1+m)%m]===data.pos[k]-1&&data.pos[(k+1)%m]===data.pos[k]-1&&data.rot[k]===data.pos[k]-1)maxima.push(k);}
 return {m,cut,threshold,pairs,matrices,accepted,boundedSizes,posIntervalHistogram:hist,unresolved,intervals,positiveTranslationHistogram:summary(data.pos),negativeTranslationHistogram:summary(data.neg),rotatedHistogram:summary(data.rot),strictAllEightTranslationMaxima:unresolved.length?null:maxima,...data};
}
import {readFileSync} from "node:fs";
const d=new URL("./borel-census/4096-translation-cut58/",import.meta.url),shards=Array.from({length:16},(_,i)=>JSON.parse(readFileSync(new URL("lane-"+i+".json",d),"utf8")));
const a=mergeTranslationCircle(shards,56);
if(process.argv.includes("--json"))console.log(JSON.stringify(a));else{const {pos,neg,rot,intervals,strictAllEightTranslationMaxima,...small}=a;console.log(JSON.stringify({...small,maximaCount:strictAllEightTranslationMaxima?.length},null,2));}
