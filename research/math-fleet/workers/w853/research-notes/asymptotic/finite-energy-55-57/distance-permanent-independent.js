"use strict";
// Sweep a matrix with entries |i-j|. An open half-edge from site i takes
// either the signed factor -i and closure factor 1, or opening factor 1
// and closure factor j. Their sum at j>i is j-i.
function distancePermanent(n){
 const B=n+1,key=(h,a,b)=>(h*B+a)*B+b;
 let states=new Map([[0,1n]]);
 for(let site=1;site<=n;site++){const j=BigInt(site),left=n-site,next=new Map();
  for(const [id,v] of states){const b=id%B,q=(id-b)/B,a=q%B,h=(q-a)/B;
   const row=[[1,0,0,-j],[1,1,0,1n],[0,0,0,BigInt(h-b)],[0,0,-1,BigInt(b)*j]];
   const col=[[1,0,0,-j],[1,0,1,1n],[0,0,0,BigInt(h-a)],[0,-1,0,BigInt(a)*j]];
   for(const [ro,ar,br,w] of row){if(!w)continue;for(const [co,ac,bc,u] of col){if(!u)continue;
    const H=h+ro+co-1;if(H>left||H<0)continue;const k=key(H,a+ar+ac,b+br+bc);next.set(k,(next.get(k)||0n)+v*w*u);}}
  }states=next;
 }
 return states.get(0)||0n;
}
module.exports={distancePermanent};