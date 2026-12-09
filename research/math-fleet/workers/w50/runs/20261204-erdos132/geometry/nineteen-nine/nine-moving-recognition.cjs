'use strict';
const words=['000000110203245022355302542064046661','010002310405053023001606024600050400'];
const sub=(a,b)=>a.map((x,i)=>x-b[i]);
const norm=([a,b])=>a*a+a*b+b*b;
function labels(word){let k=0;const m=Array.from({length:9},()=>[]);for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)m[i][j]=+word[k++];return m;}
function verify(word,points,distance){const rank=labels(word),out=[];
 for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){const value=distance(points[i],points[j]),r=rank[i][j];if(out[r]&&out[r].some((x,k)=>x!==value[k]))throw Error('equality word mismatch');out[r]=value;}
 return out;
}
// Complex coordinates are a+b*q with q=exp(pi*i/3). Each point is A+B*s.
function polynomialDistance(z,w){const A=sub(z[0],w[0]),B=sub(z[1],w[1]);return [norm(A),2*A[0]*B[0]+A[0]*B[1]+A[1]*B[0]+2*A[1]*B[1],norm(B)];}
// Here each point is A+B*t with |t|=1. Values are c0+c1*cos(theta)+c2*sqrt(3)*sin(theta).
function circularDistance(z,w){const [x,y]=sub(z[0],w[0]),[u,v]=sub(z[1],w[1]);return [norm([x,y])+norm([u,v]),2*x*u+x*v+y*u+2*y*v,y*u-x*v];}
function run(){
 const O=[0,0],I=[1,0],q=[0,1];
 const hexagon=[[O,O],[I,O],[q,O],[[-1,1],O],[[1,-1],O],[[-1,0],O],[[0,-1],O],[O,[-1,2]],[O,[1,1]]];
 const hexagonLabels=verify(words[0],hexagon,polynomialDistance);
 const triangle=[[O,O],[I,O],[I,I],[O,I],[q,O],[O,q],[I,q],[q,I],[q,q]];
 const triangleLabels=verify(words[1],triangle,circularDistance);
 const rank=labels(words[1]),signs=[];
 for(let mask=0;mask<8;mask++){
  const turn=i=>(mask&(1<<i))?[1,-1]:q;
  const pins=[[O,O],[I,O],[I,I],[O,I],[q,O],[O,turn(0)],[I,turn(1)],[turn(2),I]];
  const seen=new Map(),constraints=new Map();
  for(let i=0;i<8;i++)for(let j=i+1;j<8;j++){const f=circularDistance(pins[i],pins[j]),r=rank[i][j];if(seen.has(r)){const a=sub(f,seen.get(r));if(a.some(Boolean))constraints.set(a.join(','),a);}else seen.set(r,f);}
  const equations=[...constraints.values()];
  signs.push({mask,equations,status:mask===0?'moving chart':mask===5?'t=q, hence pins 3 and 4 coincide':'incompatible with the unit circle'});
 }
 return {words,hexagonLabels,triangleLabels,signs};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run()));
