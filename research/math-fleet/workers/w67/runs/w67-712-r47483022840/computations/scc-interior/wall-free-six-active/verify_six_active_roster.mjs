import { readFileSync } from "node:fs";
function extendCore(core){const bits=(a,n)=>Array.from({length:n},(_,i)=>i).filter(i=>a&(1<<i)),pc=a=>a?1+pc(a&(a-1)):0;
const active=Array.from({length:3},(_,i)=>(core>>(3*i))&7),cols=Array.from({length:3},(_,j)=>active.reduce((v,r,i)=>v|(((r>>j)&1)<<i),0)),af=Array.from({length:7},(_,k)=>k).filter(k=>!active.includes(k)),bf=Array.from({length:7},(_,k)=>k+1).filter(k=>!cols.includes(k));
const S={core,all:0,bothOverflow:0,positiveDegree:0,oneTrade:0,twoTrade:0,threeTrade:0,bySize:{}};const sample=[];
function admissible(rows,n,level){const win=rows.slice(3),upper=[...new Set([...rows.slice(0,3),...Array.from({length:n},(_,i)=>1<<i)])];if(level===1)return win.every(v=>upper.every(u=>(v&~u)!==0));if(level===2){const ap=[];for(let i=0;i<upper.length;i++)for(let j=0;j<=i;j++)ap.push([upper[i]|upper[j],upper[i]&upper[j]]);for(let i=0;i<win.length;i++)for(let j=0;j<=i;j++){let a=win[i]|win[j],b=win[i]&win[j];for(let[k,l]of ap)if(!(a&~k)&&!(b&~l))return false;}return true;}
const tri=(a,b,c)=>[a|b|c,(a&b)|(b&c)|(a&c),a&b&c];const pu=[];for(let i=0;i<upper.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++)pu.push(tri(upper[i],upper[j],upper[k]));for(let i=0;i<win.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){let [a,b,c]=tri(win[i],win[j],win[k]);for(let [x,y,z]of pu)if(!(a&~x)&&!(b&~y)&&!(c&~z))return false;}return true;}
for(let ar=0;ar<16;ar++)for(let br=0;br<16;br++){let ai=bits(ar,4).map(i=>af[i]),bi=bits(br,4).map(i=>bf[i]),na=3+ai.length,nb=3+bi.length,base=[...active,...ai];for(let i=0;i<3;i++)for(let j=0;j<bi.length;j++)base[i]|=((bi[j]>>i)&1)<<(j+3);
for(let word=0;word<2**(ai.length*bi.length);word++){S.all++;if(!ai.length||!bi.length)continue;S.bothOverflow++;let r=base.slice();for(let i=0;i<ai.length;i++)r[i+3]|=((word>>(i*bi.length))&((1<<bi.length)-1))<<3;let b=Array.from({length:nb},(_,j)=>r.reduce((v,x,i)=>v|((1-((x>>j)&1))<<i),0));
if(!r.slice(3).every(x=>pc(x)>=2)||!b.slice(3).every(x=>pc(x)>=2))continue;S.positiveDegree++;
if(!admissible(r,nb,1)||!admissible(b,na,1))continue;S.oneTrade++;
if(!admissible(r,nb,2)||!admissible(b,na,2))continue;S.twoTrade++;
if(!admissible(r,nb,3)||!admissible(b,na,3))continue;S.threeTrade++;
const key=na+"x"+nb;S.bySize[key]=(S.bySize[key]||0)+1;sample.push([ar,br,word]);}}
return {stats:S,sample};}

function matrices(c,ar,br,w){const act=Array.from({length:3},(_,i)=>c>>(3*i)&7),col=Array.from({length:3},(_,j)=>act.reduce((v,r,i)=>v|(((r>>j)&1)<<i),0)),a=Array.from({length:7},(_,i)=>i).filter(k=>!act.includes(k)).filter((_,i)=>(ar>>i)&1),b=Array.from({length:7},(_,i)=>i+1).filter(k=>!col.includes(k)).filter((_,i)=>(br>>i)&1),rows=[...act,...a];for(let i=0;i<3;i++)for(let j=0;j<b.length;j++)rows[i]|=((b[j]>>i)&1)<<(3+j);for(let i=0;i<a.length;i++)rows[3+i]|=((w>>(i*b.length))&((1<<b.length)-1))<<3;return [rows,b.length+3];}

function canon6(c,ar,br,w){const mat=matrices,[r,nb]=mat(c,ar,br,w),na=r.length,P=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];let best=null;
for(const a of P)for(const b of P){let core=0;for(let i=0;i<3;i++)for(let j=0;j<3;j++)core|=((r[a[i]]>>b[j])&1)<<(3*i+j);if(core!==c)continue;
let A=[],B=[];for(let i=3;i<na;i++)A.push([b.reduce((v,idx,j)=>v|(((r[i]>>idx)&1)<<j),0),i]);for(let j=3;j<nb;j++)B.push([a.reduce((v,idx,i)=>v|(((r[idx]>>j)&1)<<i),0),j]);A.sort((x,y)=>x[0]-y[0]);B.sort((x,y)=>x[0]-y[0]);let qx=Array.from({length:3},(_,i)=>c>>(i*3)&7),qy=Array.from({length:3},(_,j)=>qx.reduce((v,p,i)=>v|(((p>>j)&1)<<i),0));
let af=[0,1,2,3,4,5,6].filter(i=>!qx.includes(i)),bf=[1,2,3,4,5,6,7].filter(i=>!qy.includes(i));
let x=A.reduce((v,p)=>v|(1<<af.indexOf(p[0])),0),y=B.reduce((v,p)=>v|(1<<bf.indexOf(p[0])),0),word=0;for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++)word|=((r[A[i][1]]>>B[j][1])&1)<<(i*B.length+j);let k=x*2**20+y*2**16+word;if(best===null||k<best[0])best=[k,x,y,word];}
return best.slice(1);}

function cappedFrontier(core,list){const mat=matrices,bin=n=>n?1+bin(n&(n-1)):0;
function make(n,d){const cache=new Map;
return function(W,L,hi){let k=W|(L&W)<<7|(+hi<<14);if(cache.has(k))return cache.get(k);let best=1e9;
for(let u=0;u<=2;u++)for(let v=0;v<=2;v++)for(let w=0;w<=2;w++){let P=(u+v+w)*d*(hi?4:5),t=0;for(let a=1;a<8;a++){if(!(W&(1<<(a-1))))continue;let f=hi&&(a===1||a===2||a===4)?1:0,ub=L&(1<<(a-1))?n:d;{const x=(a&1?u:0)+(a&2?v:0)+(a&4?w:0);t+=2*d*f+Math.max(0,2-x)*(5*ub-d*f);}}best=Math.min(best,P+t);}
cache.set(k,best);return best;};}
const sets=[[47,193,9],[1,5,7],[1,6,3],[5,32,1]],lookup=sets.map(v=>make(v[0],v[1]));let kept=[],excluded=[],hist={};
for(let [a,b,w]of list){const [r,nb]=mat(core,a,b,w),na=r.length,col=Array.from({length:nb},(_,j)=>r.reduce((v,x,i)=>v|((1-((x>>j)&1))<<i),0)),ides=[r.map(v=>7-(v&7)),col.map(v=>7-(v&7))];
const all=ides.map(arr=>arr.reduce((v,i)=>v|(1<<(i-1)),0)),sides=[col.slice(3).map(set=>ides[0].reduce((v,pat,i)=>v|((set&(1<<i))?(1<<(pat-1)):0),0)),r.slice(3).map(set=>ides[1].reduce((v,pat,i)=>v|((set&(1<<i))?(1<<(pat-1)):0),0))];let scenarios=[],fails=[];
for(let high=0;high<2;high++){let f=null;if((all[high]&11)!==11){fails.push("missing_private");continue;}
for(let tst=0;tst<sets.length;tst++){let[n,d,need]=sets[tst],maxBy=[];for(let side=0;side<2;side++){let h=side===high,upper=lookup[tst],res=[-999,-999];for(let L=all[side];;L=(L-1)&all[side]){if(!(h&&5*n<=d&&(L&11))){let vol=upper(all[side],L,h),fac=10*d;if(4*vol>5*fac&&(!h||5*vol>11*fac)){let M=sides[side].map(W=>upper(W,L,h));if(M.every(v=>v>fac)){let z=bin(L);res[0]=Math.max(res[0],z);if(M.some(v=>16*v>27*fac))res[1]=Math.max(res[1],z);}}}if(L===0)break;}maxBy.push(res);}
let total=Math.max(maxBy[0][0]+maxBy[1][1],maxBy[0][1]+maxBy[1][0]);if(total<need){f=(n+"/"+d)+":"+total;break;}}
if(f)fails.push(f);else scenarios.push(high);}
if(scenarios.length)kept.push([a,b,w,scenarios]);else{excluded.push([a,b,w,fails]);let tag=fails.join("|");hist[tag]=(hist[tag]||0)+1;}}
return {kept,excluded,hist};}

function verifySix(separator,expectedRoster){
  const lines=separator.trimEnd().split("\n"),roster=["core\tA_mask\tB_mask\tcross_word\thigh_side"];let line=0;
  const perm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  const census={},cores=new Map;
  for(let w=0;w<512;w++){
    const rr=Array.from({length:3},(_,i)=>(w>>(3*i))&7),cc=Array.from({length:3},(_,j)=>rr.reduce((s,r,i)=>s|(((r>>j)&1)<<i),0));
    if(rr.includes(7)||cc.includes(0)||new Set(rr).size!==3||new Set(cc).size!==3)continue;
    let key=512;for(const p of perm)for(const q of perm){let x=0,y=0;for(let i=0;i<3;i++)for(let j=0;j<3;j++){x|=((w>>(3*p[i]+q[j]))&1)<<(3*i+j);y|=(1-((w>>(3*p[j]+q[i]))&1))<<(3*i+j);}key=Math.min(key,x,y);}
    cores.set(key,(cores.get(key)||0)+1);
  }
  const constraints=(rows,n)=>{const G=[],seen=new Set,upper=[...new Set([...rows.slice(0,3),...Array.from({length:n},(_,i)=>1<<i)])];
    const push=g=>{if(!seen.has(g.join())){seen.add(g.join());G.push(g);}};
    for(let j=0;j<n;j++)push(Array.from({length:n},(_,i)=>+(i===j)));
    for(const w of rows.slice(3))for(const u of upper){const g=Array.from({length:n},(_,i)=>((w>>i)&1)-((u>>i)&1));if(g.some(v=>v<0)||g.every(v=>v===0))push(g);}
    return G;
  };
  const dot=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0),base36=x=>parseInt(x,36);
  for(const core of [...cores.keys()].sort((a,b)=>a-b)){
    const generated=extendCore(core),qual=[],S=generated.stats;
    let yes=0,no=0;
    for(const [a,b,w] of generated.sample){
      const [rr,nb]=matrices(core,a,b,w),cc=Array.from({length:nb},(_,j)=>rr.reduce((v,x,i)=>v|((1-((x>>j)&1))<<i),0));
      const [l,r]=lines[line++].split(":");
      if(l.startsWith("!")){
        const bit=+l.slice(1),G=bit===0?constraints(rr,nb):constraints(cc,rr.length),mix=Array(G[0].length).fill(0);
        for(const item of r.split(",")){let [k,m]=item.split(".").map(base36);if(!(k>=0&&k<G.length&&m>0))throw Error("invalid dual");G[k].forEach((v,i)=>mix[i]+=m*v);}
        if(mix.some(x=>x>0))throw Error("unproved trade");
        no++;continue;
      }
      const A=Array.from(l,base36),B=Array.from(r,base36);
      if(A.length!==rr.length||B.length!==nb||[...A,...B].some(x=>!Number.isInteger(x)||x<1))throw Error("invalid weights");
      if(!constraints(rr,nb).every(g=>dot(g,B)>0)||!constraints(cc,rr.length).every(g=>dot(g,A)>0))throw Error("false primal");
      yes++;
      if(canon6(core,a,b,w).join(",")===[a,b,w].join(","))qual.push([a,b,w,A,B]);
    }
    const cap=cappedFrontier(core,qual);
    for(const [a,b,w,hi]of cap.kept)roster.push([core,a,b,w,hi.join(",")].join("\t"));
    census[core]={rootLabels:cores.get(core),extensions:S.all,positiveDegree:S.positiveDegree,oneTrade:S.oneTrade,twoTrade:S.twoTrade,threeTrade:S.threeTrade,strictlySeparable:yes,infeasibleFarkas:no,canonical:qual.length,afterMassAndSmallSources:cap.kept.length};
  }
  if(line!==lines.length||roster.join("\n")+"\n"!==expectedRoster)throw Error("roster or tape mismatch");
  return {census,certificateLines:line,remaining:roster.length-1};
}

const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
console.log(JSON.stringify(verifySix(read("six-active-separations.txt"),read("six-active-orientations.tsv")),null,2));
