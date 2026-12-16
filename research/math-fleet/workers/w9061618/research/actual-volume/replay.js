function run(){
  function floorRoot(n){if(n<2n)return n;let t=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const u=(t+n/t)>>1n;if(u>=t)return t;t=u}}
  const z=(x)=>BigInt(x), log=x=>x.toString(2).length-1, W=k=>log(z(k+1))+1;
  const schedule=(v,k,m)=>Math.max(0,Number(floorRoot(2n*z(v)*z(v))-z(v))-m*W(k));
  const rows=[];
  for(const mode of ['small','large','alternating','quarter','stepped']){
    let M=1n,V=[0],L=[0],D=[0],candidates=0,overlaps=0,separations=0,edges=0,first=undefined;
    for(let k=1;k<=768;k++){
      const j=k-1,lower=1n<<z(2*j+1),upper=2n*lower;
      const q=mode==='small'?lower+1n:mode==='large'?upper:mode==='quarter'?lower+lower/4n+1n:mode==='alternating'?(j%2?lower+1n:upper):lower+1n+((z((j*47+17)%233)*(lower-1n))/233n);
      const before=M; M*=q; const v=log(M),v0=V[k-1];V.push(v);L.push(schedule(v,k,8));D.push(schedule(v,k,24));
      if(v<v0+2*j+1||v>v0+2*j+2||v<k*k||v>k*k+k||M>=(1n<<z(v+1))||M<(1n<<z(v)))throw Error('volume');
      if((M<<z(2*k))>=(1n<<z(v0+4*j+5)))throw Error('endpoint');
      if(k>=64&&L[k]-D[k]!==16*W(k))throw Error('room');
      if(k>=32){for(let s=32;s<=k;s++){
        candidates++;if(V[s]>L[k]+L[s])continue;overlaps++;
        if(2*(L[k]+L[s])>V[k]+D[k])throw Error('volume transfer');
        if(k>=256){if(1+L[k]+L[s]>=2*L[k-1])throw Error('separation');separations++}
      }}
      if(k>=256&&D[k]<D[k-1])throw Error('deletion monotonicity');
      if(k>=32&&v>k*k&&!first)first={k,volume:v,square:k*k};
      edges++;
    }
    rows.push({mode,edges,candidates,overlaps,separations,firstExcess:first||null,volumeAt768:V[768],labelAt768:L[768]});
  }
  return {scope:'Exact integer square roots and full products for five allowable extreme or varying modulus sequences; the arithmetic inequalities use only the interval bounds on each modulus.',rows};
}
console.log(JSON.stringify(run(),null,2));
