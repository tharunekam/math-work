import {fixedDomainReplay} from "./matched-domain-search.mjs";
import {readFileSync} from "node:fs";
import {build,search} from "./seventeen-digit-lifts.mjs";
import {cohort} from "./nineteen-digit-ten-lifts.mjs";
const V=Array.from({length:25},(_,i)=>i),mod=x=>(x%5+5)%5,pack=(x,y)=>mod(x)+5*mod(y);
const add=(a,b)=>pack(a%5+b%5,(a/5|0)+(b/5|0)),sub=(a,b)=>pack(a%5-b%5,(a/5|0)-(b/5|0));
const mul=(a,b)=>pack(a%5*(b%5)-2*(a/5|0)*(b/5|0),a%5*(b/5|0)+(a/5|0)*(b%5));
const norm=a=>mod((a%5)**2+2*(a/5|0)**2),conj=a=>pack(a%5,-(a/5|0));
const transforms=V.map(a=>V.map(b=>{if(a===b)return null;
 const d=sub(b,a),inv=V.find(v=>mul(v,d)===1);
 const mappings=[false,true].map(f=>{
  const P=V.map(v=>{const u=mul(sub(v,a),inv);return 1<<(f?conj(u):u);}),tab=new Int32Array(160);
  for(let g=0;g<5;g++)for(let m=1;m<32;m++){const c=m&-m;tab[g*32+m]=tab[g*32+m-c]|P[5*g+31-Math.clz32(c)];}
  return tab;
 });return {h:norm(d),mappings};
}));
const apply=(p,x)=>p[x&31]|p[32+(x>>>5&31)]|p[64+(x>>>10&31)]|p[96+(x>>>15&31)]|p[128+(x>>>20)];
function groupPlacement(groups,T,U,code){
 const W=U^T,quotas=[0,(code>>9)&7,(code>>6)&7,(code>>3)&7,code&7],min=Math.min(...quotas.slice(1));
 let best=null;
 for(let sm=W;sm;sm&=sm-1){const a=31-Math.clz32(sm&-sm);
  for(let v=W&~(1<<a);v;v&=v-1){const b=31-Math.clz32(v&-v),{h,mappings}=transforms[a][b];
   if(quotas[h]!==min)continue;
   const B=[0,1,2,3,4].map(z=>quotas[(z*h)%5]),key=((B[1]*8+B[2])*8+B[3])*8+B[4];
   if(best&&key>best.key)continue;
   for(const p of mappings){const u=apply(p,U),t=apply(p,T);
    if(!best||key<best.key||u<best.u||(u===best.u&&t<best.t))best={key,B,u,t};
   }
  }
 }
 if(!best)throw Error("singleton anchors missing in the minimum bank");
 const id=best.key+"/"+best.u;
 if(!groups.has(id))groups.set(id,{B:best.B,U:best.u,marks:new Set()});
 groups.get(id).marks.add(best.t);
}

function replayGroups(size,mode,rows,t){
 const threshold=size+t+1,V=Array.from({length:25},(_,i)=>i);
 const mod=x=>(x%5+5)%5, digit=z=>z%5+5*((z/25|0)%5),lane=z=>[z%25/5|0,z/125|0];
 const lifts=V.map(d=>V.map(u=>d%5+5*(u%5)+25*((d/5|0)+5*(u/5|0))));
 const table=build(mode),plans=new Map(),stats={nodes:0};
 const out={size,t,mode,groups:rows.length,visits:0,deepPlacements:0,deepPossible:0,samePlacements:0,samePossible:0,possible:0,samples:[]};
 function paid(f,B){
  let total=0;for(let h=1;h<5;h++){
   let max=0;for(let c=h;c<25;c+=5){
    if(f[c]&&f[c]<threshold)return false;max+=Math.floor(f[c]/threshold);
   }
   if(max<2)return false;total+=Math.min(B[h],max);
  }return total>=9;
 }
 for(const [B,U,raw] of rows){
  const key=B.join(),support=new Set(V.filter(z=>U&(1<<z))),markSet=new Set(raw);
  if(!plans.has(key))plans.set(key,cohort(B,size,mode));
  for(const {palette} of plans.get(key).feasible){
   const ok=new Uint8Array(25);for(const c of palette)ok[c]=1;
   const near=lifts.map(L=>L.filter(w=>ok[table[0][w]]&&ok[table[1][w]]));
   search(table,mode,palette,mode==="ring"?"any":"nonaffine",stats,size,null,support,P=>{
    out.visits++;const f=new Uint16Array(25),deg=Array.from({length:size},()=>new Uint8Array(25));
    const digits=P.map(digit),index=new Uint8Array(25);for(let i=0;i<size;i++)index[digits[i]]=i;
    for(let i=0;i<size;i++)for(let j=0;j<i;j++){const c=table[P[i]][P[j]];f[c]++;deg[i][c]++;deg[j][c]++;}
    const deepCoarse=palette.every(c=>{if(!f[c]||f[c]>=threshold)return true;
     const d=deg.slice(2).map(v=>v[c]).sort((a,b)=>b-a);return f[c]+d.slice(0,t).reduce((a,b)=>a+b,0)+t*(t-1)/2>=threshold;});
    let deep=false;
    if(deepCoarse)for(const mask of raw){
     out.deepPlacements++;const g=Uint16Array.from(f),ix=[];
     for(let m=mask;m;m&=m-1){const i=index[31-Math.clz32(m&-m)];for(const c of palette)g[c]+=deg[i][c];for(const j of ix)g[table[P[i]][P[j]]]++;ix.push(i);}
     if(paid(g,B)){deep=true;out.deepPossible++;break;}
    }
    const alternatives=[[],[],[],[],[]];
    for(let i=2;i<size;i++){const z=P[i],d=digits[i],[x,y]=lane(z),opts=[[],[],[],[],[]];
     for(const w of near[d])if(w!==z&&P.every((p,j)=>i===j||ok[table[p][w]])){
      const [u,v]=lane(w);opts[mod((u-x)**2+2*(v-y)**2)].push(w);
     }
     for(let h=1;h<5;h++)if(opts[h].length)alternatives[h].push([i,opts[h]]);
    }
    let same=false;const chosen=[];
    function choose(A,start,mask){
     if(chosen.length===t){
      if(!markSet.has(mask))return false;out.samePlacements++;
      const g=Uint16Array.from(f);
      for(let a=0;a<t;a++){const [i,w]=chosen[a];for(let j=0;j<size;j++)if(j!==i)g[table[P[j]][w]]++;
       for(let k=0;k<a;k++)g[table[chosen[k][1]][w]]++;}
      return paid(g,B);
     }
     for(let k=start;k<=A.length-(t-chosen.length);k++){const [i,opts]=A[k];for(const w of opts){
      if(!chosen.every(z=>ok[table[z[1]][w]]))continue;
      chosen.push([i,w]);const yes=choose(A,k+1,mask|(1<<digits[i]));chosen.pop();if(yes)return true;
     }}return false;
    }
    for(const A of alternatives)if(A.length>=t&&choose(A,0,0)){same=true;out.samePossible++;break;}
    if(same||deep){out.possible++;if(out.samples.length<4)out.samples.push({P,B,U,same,deep});}
   });
  }
 }
 out.feasiblePortfolios=[...plans].map(([k,v])=>[k,v.feasible.length]);out.cliqueNodes=stats.nodes;return out;
}

const [tArg,sizeArg,mode,file]=process.argv.slice(2),t=Number(tArg),size=Number(sizeArg);
if(![5,6,7].includes(t)||size<20||size>22||!["ring","tangent"].includes(mode)||!file)throw Error("pass t, size, mode, and placement file");
const groups=new Map();for(const line of readFileSync(file,"utf8").split(/\r?\n/)){
 if(!line.startsWith("placement "))continue;
 const [T,U,code]=line.split(" ").slice(1).map(Number);
 if(U.toString(2).replaceAll("0","").length!==size)continue;
 if(T.toString(2).replaceAll("0","").length!==t)throw Error("wrong marked digit count");
 groupPlacement(groups,T,U,code);
}
const rows=[...groups.values()].map(g=>[g.B,g.U,[...g.marks]]);
const solver=process.argv.includes("--fixed-domains")?fixedDomainReplay:replayGroups;
console.log(JSON.stringify(solver(size,mode,rows,t),null,2));
