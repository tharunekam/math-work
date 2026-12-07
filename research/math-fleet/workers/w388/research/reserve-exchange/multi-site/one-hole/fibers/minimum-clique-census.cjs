function minimizeGraphs(k,r){
  const pair=Array.from({length:k},()=>Array(k).fill(0));let e=0;
  for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)pair[i][j]=1<<e++;
  const pc=x=>{let n=0;while(x){x&=x-1;n++}return n};
  const fall=(n,j)=>{let z=1;for(let i=0;i<j;i++)z*=n-i;return z};
  const D=Array.from({length:k+1},(_,h)=>{let s=0;for(let A=0;A<2**h;A++){const a=pc(A);s+=(a%2?-1:1)*fall(r+h-a,h-a)}return s});
  const cliqueMask=[],cliqueWeight=[];
  for(let V=0;V<2**k;V++){const h=pc(V);if(h<3)continue;let mask=0;
    for(let i=0;i<k;i++)if(V&(1<<i))for(let j=i+1;j<k;j++)if(V&(1<<j))mask|=pair[i][j];
    cliqueMask.push(mask);cliqueWeight.push(D[h]);
  }
  const min=Array(e+1).fill(Infinity),achieved=Array(e+1).fill(0);
  for(let g=0;g<2**e;g++){const s=pc(g);let val=1+k*r+s*D[2];
    for(let j=0;j<cliqueMask.length;j++)if((g&cliqueMask[j])===cliqueMask[j])val+=cliqueWeight[j];
    if(val<min[s]){min[s]=val;achieved[s]=g}
  }
  const mantel=Math.floor(k*k/4);
  for(let s=0;s<=e;s++){const q=s-mantel;
    if(q<=0||q<k/2){const analytic=1+k*r+s*D[2]+Math.max(0,q)*Math.floor(k/2)*D[3];
      if(analytic!==min[s])throw Error('incorrect optimizer count at '+[k,r,s])}}
  return {k,r,graphs:2**e,minimum:min,one_attaining_labelled_graph_mask:achieved};
}
const out=[];for(let k=3;k<=7;k++)for(let r=1;r<=3;r++)out.push(minimizeGraphs(k,r));
console.log(JSON.stringify(out));
