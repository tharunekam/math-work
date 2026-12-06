'use strict';
function verifiedLargeShapes(minimum=12) {
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const spectral=new Map();
 function valid(v,nAtoms) {
  v.sort((a,b)=>a-b);
  if(new Set(v).size!==5||v.reduce(gcd)!==1)return;
  // Check the unrestricted atom-pair condition using two independent representations.
  const ways=new Uint8Array(2*v[4]+1),atoms=[];ways[0]=1;
  for(const x of v){
    if(!ways[x])atoms.push(x);
    for(let g=x;g<ways.length;g++)ways[g]=Math.min(2,ways[g]+ways[g-x]);
  }
  if(atoms.length!==nAtoms)return;
  for(let j=0;j<atoms.length;j++)for(let k=0;k<j;k++)if(ways[atoms[j]+atoms[k]]<2)return;
  const bound=4*v[4],whole=new Uint8Array(bound+1);whole[0]=32;
  for(let g=1;g<=bound;g++)for(let i=0;i<5;i++)if(g>=v[i]&&whole[g-v[i]])
    whole[g]|=(whole[g-v[i]]&31)|(1<<i);
  for(let m=1;m<31;m++){
    const high=v[31-Math.clz32(m)],inside=new Uint8Array(4*high+1);inside[0]=1;
    for(let i=0;i<5;i++)if(m&(1<<i))for(let g=v[i];g<inside.length;g++)inside[g]|=inside[g-v[i]];
    let both=false;for(let g=1;g<inside.length;g++)if(inside[g]&&(whole[g]&(31^m)))both=true;
    if(!both)return;
  }
  spectral.set(v.join(','),v);
 }
 if(minimum<8)throw Error('the geometric bound assumes minimum >=8');
 for(let a=minimum;a<=16;a++)for(let b=a+1;b<=16;b++)if(gcd(a,b)===1)
  for(let k=2;k<=4;k++)for(let l=2;l<=4;l++)if(a<=4*l&&b<=4*k)valid([a,b,a+b,k*a,l*b],2);
 for(let a=minimum;a<=12;a++)for(let b=a+1;b<=13;b++)if(gcd(a,b)===1)
  for(let n=2;n*b-a<4*a;n++){
   const c=n*b-a;if(c<=b)continue;
   for(let y=0;y*b<=5*a;y++)for(let z=0;y*b+z*c<=5*a;z++){
    const d=y*b+z*c-a;if(d>c)valid([a,b,c,d,a+b],4);
   }
  }
 return [...spectral.values()].sort((a,b)=>{for(let i=0;i<5;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
}
if(typeof module!=='undefined')module.exports={verifiedLargeShapes};
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(verifiedLargeShapes(Number(process.argv[2]||12)),null,2));
