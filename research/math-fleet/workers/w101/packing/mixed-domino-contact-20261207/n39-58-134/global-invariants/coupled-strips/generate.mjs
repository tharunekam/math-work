import fs from 'node:fs';
function tryGroups(H,width,seed,count,side){
 const dp=Array.from({length:side+1},()=>[]);dp[0].push(0);
 for(let i=0;i<H.length;i++)for(let n=side;n>=H[i];n--)for(const m of dp[n-H[i]])dp[n].push(m|(1<<i));
 const random=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed/4294967296;};
 const sets=dp[side].map(m=>{let q=side;for(let b=m;b;b&=b-1)q=Math.min(q,width[31-Math.clz32(b&-b)]);return [m,q];});
 const out=[];let used=0;
 for(let j=0;j<count;j++){let best=null,score=-1;for(const s of sets)if(!(s[0]&used)){const v=s[1]+22*random();if(v>score){score=v;best=s;}}
   if(!best)break;out.push(best);used|=best[0];
 }
 return out;
}

function balance(W,H,S,N,groups,seed,limit){
 const size=W.length,rows=Array(N).fill(0),loads=Array(N).fill(0),owner=Array(size).fill(-1);
 const random=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed/4294967296;};
 const pick=list=>list[Math.floor(random()*list.length)];
 function shuffle(list){for(let i=list.length-1;i>0;i--){const j=Math.floor(random()*(i+1));[list[i],list[j]]=[list[j],list[i]];}return list;}
 function spaces(){return shuffle(Array.from({length:N},(_,i)=>i)).sort((i,j)=>loads[i]-loads[j]);}
 for(const [g,mask] of groups.entries()){const items=[];for(let i=0;i<size;i++)if((mask>>i)&1){owner[i]=g;for(let t=0;t<H[i];t++)items.push(i);}
   if(items.length!==N)return null;shuffle(items);items.sort((i,j)=>W[j]-W[i]);const slots=spaces();
   for(let t=0;t<N;t++){rows[slots[t]]|=1<<items[t];loads[slots[t]]+=W[items[t]];}}
 for(const i of Array.from({length:size},(_,i)=>i).filter(i=>owner[i]<0).sort((i,j)=>W[j]-W[i])){
   if(H[i]>N)return null;const slots=spaces();for(let t=0;t<H[i];t++){rows[slots[t]]|=1<<i;loads[slots[t]]+=W[i];}}
 let best=Infinity,stale=0;
 for(let it=0;it<limit;it++){
   const hi=[],lo=[],eq=[];for(let i=0;i<N;i++)(loads[i]>S?hi:loads[i]<S?lo:eq).push(i);
   if(!hi.length)return rows;
   const score=hi.reduce((s,i)=>s+loads[i]-S,0);if(score<best){best=score;stale=0;}else stale++;
   let a,b,q=random();if(q<.5){a=pick(hi);b=pick(lo);}else if(q<.86&&eq.length){a=pick(random()<.5?hi:lo);b=pick(eq);}else{a=Math.floor(random()*N);b=Math.floor(random()*N);}if(a===b)continue;
   const common=rows[a]&rows[b],different=rows[a]^rows[b],total=loads[a]+loads[b];let cw=0;
   for(let m=common;m;m&=m-1)cw+=W[31-Math.clz32(m&-m)];
   const modes=[];for(const group of groups){const m=group&different;if(m){const opts=[];for(let u=m;u;u&=u-1){const bit=u&-u;opts.push([W[31-Math.clz32(bit)],bit]);}modes.push(shuffle(opts));}}
   for(let bits=different;bits;bits&=bits-1){const bit=bits&-bits,i=31-Math.clz32(bit);if(owner[i]<0)modes.push(shuffle([[0,0],[W[i],bit]]));}
   let previous=new Map([[0,0]]);
   for(const opts of shuffle(modes)){const next=new Map();for(const [v,m] of previous)for(const [u,bit] of opts){const key=v+u;if(!next.has(key)||random()<.15)next.set(key,m|bit);}previous=next;}
   let cost=Infinity,mins=[],near=[];for(const value of previous.keys()){const c=Math.abs(cw+value-S)+Math.abs(total-cw-value-S);
     if(c<cost){cost=c;mins=[];}if(c===cost)mins.push(value);if(c<=Math.abs(loads[a]-S)+Math.abs(loads[b]-S)+3)near.push(value);}
   const value=pick(stale>1000&&random()<.04?near:mins),m=previous.get(value);
   rows[a]=common|m;rows[b]=common|(different^m);loads[a]=cw+value;loads[b]=total-loads[a];
 }
 return null;
}

function strips(z,seed){
 const S=134,groups=tryGroups(z.heights,z.widths,seed,4,S);if(groups.length!==4)return null;
 const masks=groups.map(([m])=>m);const rows=balance(z.widths,z.heights,S,S,masks,seed,10000);if(!rows)return null;
 for(let trim=0;trim<11;trim++){const mult=groups.map(g=>Math.max(1,g[1]-trim)),fixed=mult.reduce((a,b)=>a+b,0),N=S-fixed;
   const widths=z.widths.map((w,i)=>w-groups.reduce((s,[m],j)=>s+((m&(1<<i))?mult[j]:0),0));
   if(Math.max(...widths)>N)continue;const tail=balance(z.heights,widths,S,N,[],seed+83,10000);if(!tail)continue;
   return {id:z.id,rotationMask:z.rotationMask,seed,fixed,groups:masks.map((m,j)=>[m,mult[j]]),rows,columns:masks.flatMap((m,j)=>Array(mult[j]).fill(m)).concat(tail)};
 }
 return null;
}
const original=JSON.parse(fs.readFileSync(new URL('../profile-certificates.json',import.meta.url))).profiles;
const seeds=[2,1,15,4,6,4];
process.stdout.write(JSON.stringify(original.map((z,i)=>strips(z,seeds[i])))+'\n');
