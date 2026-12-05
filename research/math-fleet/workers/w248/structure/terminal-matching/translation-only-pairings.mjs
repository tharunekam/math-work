function translationMatching(n){
  const mod=x=>(x%n+n)%n;
  function bez(a,b){if(b===0)return [a,1,0];const [g,u,v]=bez(b,a%b);return [g,v,u-Math.floor(a/b)*v];}
  let C=new Int32Array(n*n).fill(-1),aa=[],cc=[],uu=[],vv=[];
  for(let a=0;a<n;a++)for(let c=0;c<n;c++){let [g,u,v]=bez(a,c),[h,k]=bez(g,n);if(h!==1)continue;C[a*n+c]=aa.length;aa.push(a);cc.push(c);uu.push(mod(u*k));vv.push(mod(v*k));}
  function id(a,b,c,d){let i=C[a*n+c];if(i<0)throw Error('invalid column');return i*n+(uu[i]*b+vv[i]*d)%n;}
  const N=aa.length*n,dist=new Uint8Array(N).fill(255),queue=new Uint32Array(N);
  let k=id(1,0,0,1),head=0,tail=1;dist[k]=0;queue[0]=k;
  const P=[];P[0]=1;
  while(head<tail){let h=queue[head++],x=h%n,i=(h-x)/n,a=aa[i],c=cc[i],b=mod(-vv[i]+x*a),d=(uu[i]+x*c)%n;
    const s=id(b,mod(-a),d,mod(-c)),si=id(mod(-b),a,mod(-d),c),j=dist[h]+1;
    for(let y of [s,si,h-x+(x+1)%n,h-x+(x+n-1)%n])if(dist[y]===255){dist[y]=j;queue[tail++]=y;P[j]=(P[j]||0)+1;}}
  if(tail!==N)throw Error('disconnected');
  const D=P.length+3,zero=()=>Array(D).fill(0);
  const out=[zero(),zero()],inside=[zero(),zero()],tot=[zero(),zero()],para=[zero(),zero()],lowl=[zero(),zero()];
  function bins(v,j,special){const n=v.length,code=v.map((h,i)=>{let t=v[(i+1)%n];return Math.abs(t-h)===1?Math.min(h,t):-1;});
    let start=code.findIndex((u,i)=>u!==code[(i+n-1)%n]);for(let i=0;i<n;i++){let d=v[i],l=v[(i+n-1)%n],r=v[(i+1)%n];tot[j][d]++;
      if(r<=d&&l<=d){out[j][d]++;if(special)para[j][d]++;}if(r>=d&&l>=d){inside[j][d]++;if(special)lowl[j][d]++;}}
    if(start===-1)return;
    for(let k=0;k<n;){let d=code[(start+k)%n],m=1;while(k+m<n&&code[(start+k+m)%n]===d)m++;
      if(d>=0&&m%2===0){if(v[(start+k)%n]===d){out[j][d]++;if(special)para[j][d]++;}
        else{inside[j][d+1]++;if(special)lowl[j][d+1]++;}}k+=m;}}
  for(let i=0;i<aa.length;i++){let a=aa[i],c=cc[i],z=C[mod(-a)*n+mod(-c)],sg=dist.slice(i*n,(i+1)*n),special=c===0&&(a===1||a===n-1);
    bins(Array.from(sg),0,special);
    if(z<i)continue;let qq=[];for(let t=0;t<n;t++){let b=mod(-vv[i]+t*a),d=(uu[i]+t*c)%n;qq.push(Math.min(sg[t],dist[id(mod(-a),mod(-b),mod(-c),mod(-d))]));}
    bins(qq,1,special);
  }
  for(let j=0;j<2;j++)for(let d=0;d+1<D;d++){if(tot[j][d]-out[j][d]!==tot[j][d+1]-inside[j][d+1])throw Error('two defects incompatible '+[n,j,d]);}
  return {n,signed:tot[0],projective:tot[1],out,inside,para,lowl};
}
console.log('n,d,signed_lower,signed_upper,T_pairs,lower_unmatched,upper_unmatched,projective_T_pairs,projective_lower_unmatched,parabolic_lower_signed,parabolic_lower_projective');
for(let n=3;n<=Number(process.argv[2]||115);n++){let {signed:g,projective:h,out,inside,para}=translationMatching(n);for(let d=0;d<g.findLastIndex(x=>x>0);d++)console.log([n,d,g[d],g[d+1],g[d]-out[0][d],out[0][d],inside[0][d+1],h[d]-out[1][d],out[1][d],para[0][d],para[1][d]].join(','));}
