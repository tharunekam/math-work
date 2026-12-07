/** Necessary geometrical frame conditions for a five-panel square with one
 * singleton. For each donor shape record possible distinguished tile labels.
 * These conditions can be applied before any expensive inventory closure. */
export function oneSingletonFrameRequirements(available,cap) {
 const max=Math.floor(Math.sqrt(cap*(cap+1)*(cap+2)/3)),stride=max+1;
 const key=(a,b)=>a*stride+b,oriented=[],has=new Set(),authorized=new Map();
 function authorize(u,v,bit){const name=Math.min(u,v)+"/"+Math.max(u,v);
   authorized.set(name,(authorized.get(name)??0n)|bit);}
 for(const s of available){const [u,v]=s.split("/").map(Number);if(v>=max)continue;
   for(const [a,b]of u===v?[[u,v]]:[[u,v],[v,u]]){has.add(key(a,b));oriented.push([a,b]);}}
 let frames=0;
 for(let k=1;k<=cap;k++){const bit=1n<<BigInt(k-1);
   for(const [c,h] of [[k,k+1],[k+1,k]])for(let S=2*Math.ceil((Math.max(c,h)+1)/2);S<=max;S+=2){
     const d=S-c,t=S-h,bs=[],gs=[];
     for(let b=1;b<h;b++)if(has.has(key(d,b)))bs.push(b);
     for(let g=1;g<d;g++)if(has.has(key(c+g,t)))gs.push(g);
     for(const b of bs)for(const g of gs){const q=h-b;
       if(!has.has(key(g,q))||!has.has(key(d-g,S-b)))continue;
       frames++;authorize(d,b,bit);authorize(c+g,t,bit);authorize(g,q,bit);authorize(d-g,S-b,bit);}
   }
   for(const [g,q] of [[k,k+1],[k+1,k]])for(const [c,h]of oriented){
     const b=h-q;if(b<1)continue;
     for(let S=2*Math.ceil((Math.max(c+g,h)+1)/2);S<=max;S+=2){
       if(!has.has(key(S-c,b))||!has.has(key(c+g,S-h))||!has.has(key(S-c-g,S-b)))continue;
       frames++;authorize(c,h,bit);authorize(S-c,b,bit);authorize(c+g,S-h,bit);authorize(S-c-g,S-b,bit);}
   }
 }
 return {frames,requirements:[...authorized].map(([s,m])=>[s,m.toString(16)])};
}
