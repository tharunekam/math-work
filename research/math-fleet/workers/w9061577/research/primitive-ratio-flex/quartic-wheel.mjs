function latticeQuartic(C,amin,amax,bmin,bmax,wheel,firstOnly=true){
 const F=C.map(BigInt),ms=[64,63,65,25,27,49,121,169,17,19,23,29,31,37,41,43,47,53,59,61,67];
 const mod=(a,m)=>(a%m+m)%m,gcd=(a,b)=>{a=Math.abs(a);while(b)[a,b]=[b,a%b];return a;};
 const root=x=>{if(x<2n)return x;let g=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){const h=(g+x/g)/2n;if(h>=g)return g;g=h;}};
 function allowed(m){
  const c=F.map(x=>Number((x%BigInt(m)+BigInt(m))%BigInt(m))),sq=new Uint8Array(m);for(let y=0;y<m;y++)sq[y*y%m]=1;
  return Array.from({length:m},(_,b)=>{let pw=1;const e=c.map(k=>{const s=k*pw%m;pw=pw*b%m;return s;});
   return Uint8Array.from({length:m},(_,a)=>gcd(gcd(a,b),m)===1?sq[e.reduce((s,k)=>(s*a+k)%m)]:0);
  });
 }
 const dir=allowed(wheel).map(r=>{const a=[];for(let i=0;i<r.length;i++)if(r[i])a.push(i);return a;});
 const tables=ms.map(m=>{const dirs=allowed(m),weights=dirs.map(row=>row.reduce((s,x)=>s+x,0)/m),masks=new Uint32Array(m*m);
  const step=wheel%m,ncy=gcd(step,m);
  for(let b=0;b<m;b++)for(let j=0;j<ncy;j++){let a=j,mask=0;const r=dirs[b];for(let i=0;i<32;i++)mask|=r[(a+i*step)%m]<<i;
   for(let h=0;h<m/ncy;h++){masks[b*m+a]=mask;mask=(mask>>>1)|(r[(a+32*step)%m]<<31);a=(a+step)%m;}}
  return{m,weights,masks};
 });
 const hits=[];let passed=0,blocks=0;
 for(let b=bmin;b<=bmax;b++){const bases=dir[b%wheel];if(!bases.length)continue;
  const order=tables.map(t=>({t,w:t.weights[b%t.m]})).sort((a,b)=>a.w-b.w);if(!order[0].w)continue;
  const live=order.filter(e=>e.w<1).map(({t})=>[t.masks,(b%t.m)*t.m,t.m]);
  const B=BigInt(b),f=F.map((c,i)=>c*B**BigInt(i));
  for(const r of bases){
   const a0=amin+mod(r-amin,wheel),off=live.map(x=>mod(a0,x[2]));
   for(let stride=0;a0+stride<=amax;stride+=32*wheel){blocks++;let ok=-1;
    for(let j=0;j<live.length&&ok;j++){const [masks,base,k]=live[j];ok&=masks[base+(off[j]+stride)%k];}
    while(ok){const bit=31-Math.clz32(ok&-ok);ok&=ok-1;const a=a0+stride+bit*wheel;
     if(a>amax||gcd(a,b)!==1)continue;passed++;const A=BigInt(a),s=f.reduce((s,k)=>s*A+k);
     if(s<0n)continue;const y=root(s);if(y*y===s){hits.push([a,b,String(y)]);if(firstOnly)return {bounds:[amin,amax,bmin,bmax],wheel,blocks,passed,hits,complete:false};}
    }
   }
  }
 }
 return{bounds:[amin,amax,bmin,bmax],wheel,blocks,passed,hits,complete:true};
}

const rows = [[3,5,385,[513,-23520,-171690,271440,-7899651]],[5,7,525,[-209943,-136584,294246,704964,149025]],[1,11,693,[71424,-754740,-643788,89448,-719871]],[3,13,728,[-85346,-16402,-290232,-461044,60097]]];
const args = process.argv.slice(2);
if (!args.length || args[0] === "--control") {
 console.log(JSON.stringify(latticeQuartic([64,0,480,-128,100],-1200,1200,1,1200,105,false)));
} else {
 const chosen = rows.filter(([u,v])=>args[0] === "--all" || (u === +args[0] && v === +args[1]));
 if (!chosen.length) throw Error("use --control, --all, or u v");
 for (const [u,v,wheel,F] of chosen) console.log(JSON.stringify({u,v,...latticeQuartic(F,-350000,350000,1,350000,wheel,false)}));
}
