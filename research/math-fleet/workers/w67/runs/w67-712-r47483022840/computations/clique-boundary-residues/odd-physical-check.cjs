function oddFamilies(n,r){
 const N=1<<n,pc=new Uint8Array(N),groups=Array.from({length:n+1},()=>[]);for(let w=0;w<N;w++){if(w)pc[w]=pc[w>>1]+(w&1);groups[pc[w]].push(w);}const edges=groups[r],masks=groups[r+1].map(q=>edges.reduce((v,e,i)=>v|((e&q)===e?1<<i:0),0)),bits=new Uint8Array(1<<edges.length);for(let i=1;i<bits.length;i++)bits[i]=bits[i>>1]+(i&1);
 const L=groups[r-1].length,k=n-r-1,t=n-r;let safe=0,max=0,finiteTight=0,sampleTight=0;
 for(let F=0;F<bits.length;F++){let s=0,ok=true;for(const mask of masks){const b=bits[F&mask];if(b>r){ok=false;break;}s+=b*(r-b);}if(!ok)continue;safe++;let e=bits[F];max=Math.max(max,e);let densityR=r*e*(L*(n-r+1)-r*e),left=L*(k*t*e+2*e*t*(t-1)/2),right=k*densityR+L*groups[r+2].length*r*(r+1),sl=k*s+groups[r+2].length*r*(r+1)-t*k*e;if(left>right||sl<0||L*(t*e+s)>densityR)throw Error('finite boundary');if(left===right)finiteTight++;if(sl===0)sampleTight++;}return {n,r,safe,max,finiteTight,sampleTight};
}
console.log(JSON.stringify([oddFamilies(5,3), oddFamilies(6,3)],null,2));
