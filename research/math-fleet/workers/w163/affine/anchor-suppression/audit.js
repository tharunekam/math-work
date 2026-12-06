"use strict";
function audit(){
  let seed=16305; function bit(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>31}
  const out={templates:0,planesMeetingAnchor:0,oneAnchor:0,twoAnchors:0,fourAnchors:0,overlapTriples:0,compatibleAnchorTriples:0};
  const check=(x,m)=>{if(!x)throw Error(m)};
  for(let m=2;m<=6;m++)for(let h=0;h<=m;h++)for(let rep=0;rep<4;rep++){
    const N=1<<m,H=1<<h, Q=N/H, f=Array.from({length:H},bit);
    f[0]=0;
    const t=new Map(), chosen=new Map();
    function line(x,y){return [x,y,x^y].sort((a,b)=>a-b)}
    function old(x,y,z){const [a,b,c]=line(x^y,x^z),k=a+","+b;
      if(c<H && rep%2===0)return f[a]^f[b]^f[c];
      if(!t.has(k))t.set(k,bit());return t.get(k);}
    function g(x,y){if(x===y)return 0;
      let a=x>>h,b=y>>h;
      if(a===b)return f[x^y]^(a===0?1:0);
      if(!a||!b)return 0;
      const l=line(a,b),k=l.slice(0,2).join(",");
      if(!chosen.has(k)){let v=1+((bit()*4+bit()*2+bit())%6);chosen.set(k,v)}
      const edges=[[l[0],l[1]],[l[0],l[2]],[l[1],l[2]]];
      if(a>b)[a,b]=[b,a];return (chosen.get(k)>>edges.findIndex(e=>e[0]===a&&e[1]===b))&1;}
    function tri(x,y,z){return g(x,y)^g(x,z)^g(y,z)}
    function faces(v){return [tri(v[0],v[1],v[2]),tri(v[0],v[1],v[3]),tri(v[0],v[2],v[3]),tri(v[1],v[2],v[3])]}
    out.templates++;
    for(let x=0;x<N;x++)for(let y=x+1;y<N;y++)for(let z=y+1;z<N;z++){
      const w=x^y^z;if(w<=z)continue;
      const v=[x,y,z,w],n=v.filter(a=>a<H).length;if(!n)continue;
      out.planesMeetingAnchor++;const s=faces(v);
      if(n===1){out.oneAnchor++;check(new Set(s).size===2,"one anchor")}
      if(n===2){out.twoAnchors++;check(new Set(s).size===2,"two anchors")}
      if(n===4){out.fourAnchors++;check(s.every(a=>a===(f[x^y]^f[x^z]^f[y^z]^1)),"four anchors");if(rep%2===0)check(s.every(a=>a!==old(x,y,z)),"compatible anchor")}
    }
    // Directly evaluate the three 3+1 faces for overlap triples at every anchor
    // in small ambient spaces; sample all triples at the first/last anchor otherwise.
    const anchors=N<=16?Array.from({length:H},(_,i)=>i):Array.from(new Set([0,H-1]));
    for(const s of anchors)for(let x=0;x<N;x++)for(let y=x+1;y<N;y++)for(let z=y+1;z<N;z++){
      const a=[x,y,z],b=a.map(v=>v^s),v=old(x,y,z);
      const pass=b.every(d=>tri(x^d,y^d,z^d)===v);
      const same=(x>>h)===(y>>h)&&(y>>h)===(z>>h);
      out.overlapTriples++;
      if(!same)check(!pass,"cross-coset overlap");
      if(rep%2===0){out.compatibleAnchorTriples++;check(!pass,"compatible anchor overlap")}
      if(pass)check(same&&v===(f[x^y]^f[x^z]^f[y^z]^1),"surviving overlap profile");
    }
  }
  return out;
}
console.log(JSON.stringify(audit()));
