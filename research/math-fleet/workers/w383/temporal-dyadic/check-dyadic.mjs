function orbitAudit(K){
 const h=2**K,M=2*h,l=1n<<BigInt(M),rows=[l];
 for(let t=0;t<M;t++){let a=rows.at(-1);rows.push((a<<1n)^(a|(a>>1n)));}
 const bit=n=>Number((n>>BigInt(M))&1n);let v=rows.slice(0,-1).map(a=>a&(a>>1n)),out=[];
 for(let k=0;k<=K;k++){let n=2**k,b=BigInt(n),cells=[[0,0],[0,0]],S=0,maximum=0,black0=0,upper=0,detail=[];
   for(let t=0;t+n<=M;t++){let a=rows[t];if((rows[t+n]^(a<<b)^a^(a>>b))!==v[t])throw Error('full row '+k+' '+t);
    if(t<n){let c=bit(a),q=bit(v[t]),z=bit(rows[t+n]);if(z!==(c^q))throw Error('singleton');cells[c][q]++;black0+=c;upper+=z;S+=z?1:-1;maximum=Math.max(maximum,Math.abs(S));if(t+1===n||((t+1)&t)===0)detail.push([t+1,S]);}
   }out.push({k,half:n,lowerHalfBlack:black0,upperHalfBlack:upper,sourceByCenter:cells,signedUpper:S,worstUpperPrefix:maximum,dyadicUpperPrefixes:detail});
   if(k<K){let next=[];for(let t=0;t+2*n<=M;t++){let a=v[t];next.push(v[t+n]^(a<<b)^a^(a>>b));}v=next;}
 }return {largestExponent:K,finalTime:M,spatialRowsChecked:out.reduce((a,r)=>a+M-r.half+1,0),blocks:out};
}

console.log(JSON.stringify(orbitAudit(Number(process.argv[2]||13)),null,2));
