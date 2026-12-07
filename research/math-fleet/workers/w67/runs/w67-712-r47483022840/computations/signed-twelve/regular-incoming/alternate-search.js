function alternateSearch(signatures){
 const N=12,idx=Array.from({length:N},(_,j)=>j),degree=signatures.map(r=>r.d),h=signatures.map(r=>r.h),pc=Array.from({length:4096},(_,m)=>{let u=m,n=0;while(u){u-=u&-u;n++;}return n;});
 function setChoices(i) {
   let ret=[0];for(let d=1;d<=5;d++){
     const g=idx.filter(j=>j!==i&&degree[j]===d),num=signatures[i].input[d],choices=[];
     for(let m=0;m<1<<g.length;m++)if(pc[m]===num)choices.push(g.reduce((b,j,t)=>(m>>t&1)?b|1<<j:b,0));
     ret=ret.flatMap(x=>choices.map(y=>x|y));
   }return ret;
 }
 // Two masks determine both directions and the number of common incoming arcs.
 const flex=idx.map(i=>idx.map(j=>Array.from({length:11},(_,fork)=>{
   const ok=[];for(let common=0;common<=Math.min(h[i],h[j]);common++){
      const gap=fork-4+2*common;
      if(gap>=0&&gap<=4&&!(h[i]===2&&h[j]===2&&!common&&!gap))ok.push(5*common+gap);
   }return ok.reduce((m,b)=>m|1<<b,0);
 })));
 const decomposed=new Map();function options(a,b){
   const key=a+32768*b;if(decomposed.has(key))return decomposed.get(key);
   const vals=[];for(let e=0;e<15;e++){if(a&(1<<e))vals.push(e);if(b&(1<<e))vals.push(25+e);}
   const z={vals,lo:Math.min(...vals.map(e=>e%5)),hi:Math.max(...vals.map(e=>e%5)),
     hmin:Math.min(...vals.map(e=>Math.floor(e/5)%5)),hmax:Math.max(...vals.map(e=>Math.floor(e/5)%5)),amin:a?0:1,amax:b?1:0};
   decomposed.set(key,z);return z;
 }
 let nodes=0,k4=0,filtered=0;
 function supports(ds,i,mask){
   const goals=[degree[i],2*h[i],4],blocks=[];let l=0,high=0,ls=0,hs=0,la=0,ha=0;
   for(let j=11;j>=0;j--)if(i!==j){let no=0,yes=0;const incoming=mask>>j&1,base=incoming*(degree[j]-1);
     for(const m of ds[j]){if(m&(1<<i)){if(!incoming)yes|=flex[i][j][pc[m&mask]+degree[i]-1];}
       else no|=flex[i][j][pc[m&mask]+base];}
     if(!no&&!yes)return false;const v=options(no,yes);blocks.push(v.vals);
     l+=v.lo;high+=v.hi;ls+=v.hmin;hs+=v.hmax;la+=v.amin;ha+=v.amax;
     if(l>4||ls>goals[1]||la>goals[0])return false;
   }
   if(high<4||hs<goals[1]||ha<goals[0])return false;
   // Work backwards from the exact remaining budgets; memoize locally.
   blocks.sort((a,b)=>a.length-b.length);const memo=new Uint8Array(11*150);
   function spend(t,a,s,d){if(t===11)return a+s+d===0;const k=150*t+25*a+5*s+d;if(memo[k])return false;
     for(const x of blocks[t]){const da=Math.floor(x/25),ds=Math.floor(x/5)%5,dd=x%5;
       if(da<=a&&ds<=s&&dd<=d&&spend(t+1,a-da,s-ds,d-dd))return true;}
     memo[k]=1;return false;
   }return spend(0,...goals);
 }
 function forbidden(ds){
   const may=ds.map(ms=>ms.reduce((a,b)=>a|b,0)),holeCount=Array(N).fill(0),must=new Set();
   for(let m=0;m<4096;m++)if(pc[m]===4){let fork=false,z=0,rest=m;
     for(const i of idx)if(m&(1<<i)){if(!h[i]){z++;rest^=1<<i;}
       let canPoint=0;for(const j of idx)if((m&(1<<j))&&(may[j]&(1<<i)))canPoint++;
       if(canPoint>=2){fork=true;break;}}
     if(fork)continue;if(z>=2)return true;
     if(z===1&&!must.has(rest)){must.add(rest);if(must.size>5)return true;for(const j of idx)if((rest&(1<<j))&&++holeCount[j]>h[j])return true;}
   }return false;
 }
 function solve(ds){
   nodes++;for(;;){let dirty=false;
     for(let i=N-1;i>=0;i--){const old=ds[i],ok=old.filter(m=>supports(ds,i,m));if(!ok.length)return false;
       if(old.length!==ok.length){filtered+=old.length-ok.length;dirty=true;ds[i]=ok;}}
     if(forbidden(ds)){k4++;return false;}if(!dirty)break;
   }
   // Split a single directed arc inside the smallest undetermined set of alternatives.
   let target=-1;for(let i=N-1;i>=0;i--)if(ds[i].length>1&&(target<0||ds[i].length<ds[target].length))target=i;
   if(target<0)return true;let bit=-1,value=-1;
   for(let j=N-1;j>=0;j--){const count=ds[target].reduce((n,m)=>n+((m>>j)&1),0),v=Math.min(count,ds[target].length-count);
     if(v>value){value=v;bit=j;}}
   if(value<1)throw Error("Distinct masks have no splitting bit");
   for(const part of [1,0]){const child=ds.slice();child[target]=ds[target].filter(m=>(m>>bit&1)===part);if(solve(child))return true;}
   return false;
 }
 const possible=solve(idx.map(setChoices));return {possible,nodes,k4,filtered};
}
module.exports={alternateSearch};
