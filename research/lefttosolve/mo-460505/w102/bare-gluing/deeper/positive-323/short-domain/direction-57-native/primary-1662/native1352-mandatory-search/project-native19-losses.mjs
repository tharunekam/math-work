import { readFileSync } from 'node:fs';
import { loadEnvironment } from './screen-required-1352.mjs';
export function projectMark19(G,remaining) {
 const alive=new Set(remaining),rows=G.nativeIds[19],before=new Map(),after=new Set();
 const markLongs=[35,89,135],N=G.N;
 for(const id of rows){
   for(const [d,t] of G.bank.get('19:'+id)){
     if(t===0)continue;
     const arms=G.arms(d,t).sort((a,b)=>a-b),key=arms[0]*N+t;
     if(arms[0]!==d)continue;
     const common=markLongs.find(p=>arms.includes(p)||G.rep[t]===p);
     if(common===undefined)continue;
     let seen=before.get(key);if(!seen){seen={axis:d,sum:t,arms,common_long:common,original_carriers:[]};before.set(key,seen);}
     seen.original_carriers.push(id);
     if(alive.has(id))after.add(key);
   }
 }
 const newFamilies=[];
 for(const [k,r]of before)if(!after.has(k)){
   if(r.arms.some(d=>{const n=d*N+r.sum;return G.bans.some(b=>b[n>>>3]&(1<<(n&7)));}))continue;
   newFamilies.push(r);
 }
 newFamilies.sort((a,b)=>a.axis-b.axis||a.sum-b.sum);
 return {initial:before.size,remaining:after.size,forbidden:newFamilies};
}

const [file]=process.argv.slice(2);if(!file)throw Error('usage: node project-native19-losses.mjs first-two-complete.json');
const receipt=JSON.parse(readFileSync(file,'utf8')),G=loadEnvironment(),out=projectMark19(G,receipt.first_possible_rows);
if(out.initial!==101||out.remaining!==72||out.forbidden.length!==29)throw Error('wrong original signed inputs');
console.log(JSON.stringify({specimen:323,condition:'7:1352',post141:'0759fc7eaf7896e85a53a30f3ef981a278482118',original_mark:19,known_long:[[35,112],[89,112],[135,112]],proof:'The span of every listed signed family includes its displayed known nonshort direction in the original native mark 19. Distinct vector planes cannot share a nonshort direction. Its unique possible vector host must therefore be the selected native mark19 plane, and all original 226 possible native tables that carry this family have been excluded under donor 1352.',...out}));

