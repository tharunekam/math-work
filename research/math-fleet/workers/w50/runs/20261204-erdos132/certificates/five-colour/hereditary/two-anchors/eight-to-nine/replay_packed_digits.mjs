function checkEncoded(data){
const tipWord=(keys,e)=>keys.map((s,j)=>[s,Array.from({length:j},(_,i)=>+e[(j*(j-1))/2+i]).reduce((d,v)=>5*d+v,0)]).reverse();
const drop=(w,i)=>w.filter((_,j)=>i!==j).map(([s,h],j)=>{if(j>=i)return[s,h];const d=5**(i-j-1);return[s,h%d+Math.floor(h/(5*d))*d]});
const k=JSON.stringify;const out={};for(const tag of data.shapes){const old=data.records[tag].old.map(([s,e])=>tipWord(s,e)),fresh=data.records[tag].targets.map(([s,e])=>tipWord(s,e));
const bank=new Set(old.map(k)),target=new Set(fresh.map(k)),outcomes=new Set;let tests=0,passes=0;
const tails=new Map;for(const [h,...rest]of old){const pk=k(rest);if(!tails.has(pk))tails.set(pk,[]);tails.get(pk).push(h);}
for(const [t,hs]of tails)for(const x of hs)for(const y of hs)if(y[0]<x[0])for(let e=0;e<5;e++){const w=[[x[0],5*x[1]+e],y,...JSON.parse(t)];tests++;if(w.every((_,i)=>bank.has(k(drop(w,i))))){passes++;if(!target.has(k(w)))throw Error('unsound');outcomes.add(k(w));}}if(outcomes.size!==target.size)throw Error('incomplete');out[tag]={tests,passes,allTargetWords:outcomes.size};
}return out;}
import {readFileSync} from "node:fs";
const result=checkEncoded(JSON.parse(readFileSync(process.argv[2],"utf8")));console.log(JSON.stringify(result,null,2));
