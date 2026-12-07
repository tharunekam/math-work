// Replay every two-donor obligation using independent enumeration of missing-label subsets.
// Run: node two_donor_replay.mjs two-donor-obligations.json
import {readFileSync} from "node:fs";
function eventBox(width,height,mask,cap){
 const ks=[];let m=BigInt('0x'+mask);for(let k=1;m;k++,m>>=1n)if(m&1n)ks.push(k);
 if(ks.length>26)throw Error('26-label limit');ks.reverse();const all=2**ks.length-1,masklimit=(2n<<BigInt(width))-1n,end=new Int16Array(height+1),trace=[],lastAt=new Map();let visits=0,roots=0,cut=false,pruned=0,lastMask=0,maxLevel=0;
 function fill(y,gap,rem,start){if(!gap){if(!y)roots++;return event(y,rem);}if(start>=ks.length)return false;
 let b,low=0,hi=0;for(let i=start;i<ks.length;i++){if(rem&(1<<i)&&ks[i]<=gap&&ks[i]<=height-y){hi+=ks[i]+1;low=ks[i];}}if(hi<gap||low===0||low>gap)return false;
 for(let i=start;i<ks.length;i++){b=1<<i;if(!(rem&b))continue;const k=ks[i];for(let w=k;w<=k+1;w++){if(w>gap)continue;let h=2*k+1-w;if(y+h>height)continue;
  end[y+h]+=w;trace.push([k,y,w,h]);if(fill(y,gap-w,rem^b,i+1))return true;trace.pop();end[y+h]-=w;if(cut)return false;}}
 return false;}
 function event(y,rem){if(++visits>cap){cut=true;return false;}if(trace.length>maxLevel)maxLevel=trace.length;let yy=y+1;while(yy<height&&!end[yy])yy++;if(yy===height)return !rem&&end[height]===width;
 if(!rem)return false;const k=ks[31-Math.clz32(rem&-rem)];if(k>height-yy){pruned++;return false;}
 let val=0n,p=1n;for(let q=rem;q;q&=q-1){let v=ks[31-Math.clz32(q&-q)],w=BigInt(v);p=(p|(p<<w)|(p<<(w+1n)))&masklimit;}
 let sum=0;for(let i=yy;i<height;i++){sum+=end[i];if(end[i]&&!(p&(1n<<BigInt(sum)))){pruned++;return false;}}
 return fill(yy,end[yy],rem,0);}
 const found=fill(0,width,all,0);return {width,height,mask,status:found?'projection':cut?'partial':'excluded',visits,roots,pruned,maxTilesInSomeSchedule:maxLevel,schedule:found?trace:[]};}
function replayTwin(input) {
 const cache=new Map,stats={trials:0,distinct:0,nodes:0,partial:0,survive:0};
 function labels(x){let q=[];while(x){let b=x&-x;q.push(b.toString(2).length);x^=b;}return q;}
 function fits(mask,w){let dp=1n;for(const k of labels(mask)){if(k>=w)return false;const a=dp<<BigInt(k);dp|=a|(a<<1n);}return !!(dp&(1n<<BigInt(w)))&&!!(dp&(1n<<BigInt(w+1)));}
 function project(k,m){const id=k+':'+m.toString(16);if(cache.has(id))return cache.get(id);const mask=m.toString(16);let r=eventBox(k,k+1,mask,50000);stats.nodes+=r.visits;if(r.status==='projection'){const s=eventBox(k+1,k,mask,50000);stats.nodes+=s.visits;if(s.status!=='projection')r=s;}stats.distinct++;if(r.status==='partial')stats.partial++;cache.set(id,r.status);return r.status;}
 for(const item of input.cases){const mask=BigInt('0x'+item.residualMask),ls=labels(mask),[a,b]=item.donors,goal=a*(a+1),first=ls.slice(0,ls.length>>1),second=ls.slice(ls.length>>1),groups=new Map;let potential=0;
 function sums(group,callback){function visit(i,x,m){if(x>goal)return;if(i===group.length){callback(x,m);return;}const k=group[i];if(k<b)visit(i+1,x,m);if(k<a)visit(i+1,x+k*(k+1),m|(1n<<BigInt(k-1)));}visit(0,0,0n);}
 sums(first,(x,m)=>{if(!groups.has(x))groups.set(x,[]);groups.get(x).push(m);});sums(second,(z,h)=>{for(const m of groups.get(goal-z)||[]){let u=h|m,v=mask^u;if(a===b&&u>v||!fits(u,a)||!fits(v,b))continue;potential++;if(project(a,u)!=='excluded'&&project(b,v)!=='excluded')stats.survive++;}});
 if(potential!==item.areaTargets)throw Error('partition mismatch '+item.residualMask+'/'+a+'/'+b+' '+potential+' '+item.areaTargets); stats.trials+=potential;}
 return stats;
}
const result=replayTwin(JSON.parse(readFileSync(process.argv[2],'utf8')));
console.log(JSON.stringify(result));
if(result.trials!==12051||result.survive!==0)process.exitCode=1;
