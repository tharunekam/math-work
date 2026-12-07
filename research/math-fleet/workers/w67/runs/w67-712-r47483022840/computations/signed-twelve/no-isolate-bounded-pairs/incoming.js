function incomingTest(sig, marks, fullSearch=false) {
 const n=sig.length,lim=1<<n,bc=new Uint8Array(lim),degmask=Array(7).fill(0);
 for(let b=1;b<lim;b++)bc[b]=1+bc[b&(b-1)];
 sig.forEach((v,i)=>degmask[v.d]|=1<<i);
 const start=sig.map((v,i)=>{const a=[];for(let b=0;b<lim;b++)if(!(b>>i&1)&&v.input.every((c,j)=>c===bc[b&degmask[j]]))a.push(b);return a;});
 let visits=0,tests=0,rounds=0,branches=0;
 const hcap=sig.map((v,i)=>sig.map((w,j)=>marks?bc[marks[i]&marks[j]]:Math.min(v.h,w.h)));
 function available(i,b,j,c) {
  const s=sig[i],t=sig[j],forward=c>>i&1,reverse=b>>j&1;
  if(forward&&reverse)return 0;
  const fork=bc[b&c]+(s.d-1)*forward+(t.d-1)*reverse;
  let out=0,cap=hcap[i][j];for(let h=marks?cap:0;h<=cap;h++){
    const delta=fork-4+2*h;if(delta>=0&&delta<=4)out|=1<<(delta+5*h);
  }return out;
 }
 // Each bit denotes a possible (pair deficit, shared holes) with the tested arc direction.
 function support(i,b,domains) {
  visits++;
  let groups=[],olo=0,ohi=0,dlo=0,dhi=0,hlo=0,hhi=0;
  for(let j=0;j<n;j++)if(i!==j){
    const al=[0,0];for(const c of domains[j]){tests++;al[c>>i&1]|=available(i,b,j,c);}
    if(!(al[0]|al[1]))return false;
    let arr=[],ds=10,db=-1,hs=10,hb=-1;
    for(let o=0;o<=1;o++){let m=al[o];while(m){let t=31-Math.clz32(m&-m),d=t%5,h=(t-d)/5;m&=m-1;arr.push([o,d,h]);ds=Math.min(ds,d);db=Math.max(db,d);hs=Math.min(hs,h);hb=Math.max(hb,h);}}
    olo+=!al[0]?1:0;ohi+=al[1]?1:0;dlo+=ds;dhi+=db;hlo+=hs;hhi+=hb;groups.push(arr);
  }
  const D=sig[i].d,H=2*sig[i].h;
  if(olo>D||ohi<D||dlo>4||dhi<4||hlo>H||hhi<H)return false;
  // Track the reachable (outdegree, shared-hole count, total deficit) triples.
  groups.sort((x,y)=>x.length-y.length);
  let cur=[0],seen=new Uint8Array(256);
  for(const g of groups){const nxt=[];seen.fill(0);for(const key of cur){
    const d=key%5, sh=Math.floor(key/5)%5, out=Math.floor(key/25);
    for(const [a,f,p] of g)if(out+a<=D&&sh+p<=H&&d+f<=4){let k=key+25*a+5*p+f;if(!seen[k]){seen[k]=1;nxt.push(k);}}
  }if(!nxt.length)return false;cur=nxt;}
  return cur.includes(25*D+5*H+4);
 }
 function solve(domains){
  for(;;){rounds++;let changed=false;for(let i=0;i<n;i++){const v=domains[i].filter(b=>support(i,b,domains));if(!v.length)return false;if(v.length!==domains[i].length)changed=true;domains[i]=v;}if(!changed)break;}
  if(!fullSearch)return domains;
  let i=-1;for(let j=0;j<n;j++)if(domains[j].length>1&&(i<0||domains[j].length<domains[i].length))i=j;
  if(i<0)return domains;
  for(const v of domains[i]){branches++;const copy=domains.slice();copy[i]=[v];const r=solve(copy);if(r)return r;}
  return false;
 }
 const dom=solve(start.map(x=>x.slice()));
 return {remains:!!dom,sizes:dom?dom.map(a=>a.length):[],visits,tests,rounds,branches};
}
module.exports={incomingTest};
