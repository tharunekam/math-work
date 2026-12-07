function census(width,height,b) {
  const sites=Array.from({length:width*height},(_,i)=>{const x=i%width,y=Math.floor(i/width);return [x,y,x*x+b*x*y+y*y]});
  const triples=new Map(),centers=new Map(),gcd=(x,y)=>y?gcd(y,x%y):Math.abs(x);
  function define(i,j,k){const [x,y,q]=sites[i],[x1,y1,q1]=sites[j],[x2,y2,q2]=sites[k];
    let d=(x1-x)*(y2-y)-(x2-x)*(y1-y);if(!d)return -1;
    let u=(q1-q)*(y2-y)-(q2-q)*(y1-y),v=(x1-x)*(q2-q)-(x2-x)*(q1-q);
    let g=gcd(gcd(u,v),d)*(d<0?-1:1);d/=g;u/=g;v/=g;
    const key=[u,v,d].join(',');if(!centers.has(key)){centers.set(key,{id:centers.size,dual:[u,v,d],z:sites.map(([a,c,r])=>d*r-u*a-v*c)})}return centers.get(key).id}
  const N=sites.length;for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)for(let k=j+1;k<N;k++)triples.set((i*N+j)*N+k,define(i,j,k));
  const ctab=Array.from(centers.values()),histogram={},example={};let configurations=0;
  function test(P){const cs=new Set();for(let i=0;i<4;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<6;k++)cs.add(triples.get((P[i]*N+P[j])*N+P[k]));cs.delete(-1);
    const ok=[];for(const id of cs){const c=ctab[id];if(new Set(P.map(i=>c.z[i])).size<=2)ok.push(c.dual)}
    if(ok.length>5)throw Error('six-pin bound failed');
    ++configurations;histogram[ok.length]=(histogram[ok.length]||0)+1;if(!example[ok.length])example[ok.length]={pins:P.map(i=>sites[i].slice(0,2)),observers_in_dual_coordinates:ok};}
  function choose(P,i){if(P.length===6){test(P);return}for(let j=i;j<=N-6+P.length;j++)choose([...P,j],j+1)}
  choose([],0);const max=Math.max(...Object.keys(histogram).map(Number));return {width,height,form:[1,b,1],configurations,histogram,maximum:max,witness:example[max]};}

console.log(JSON.stringify([census(5,4,0),census(5,4,1)],null,2));
