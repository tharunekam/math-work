function checkMarkedRecurrences(n){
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
  const D=P.length+3,m=Math.floor(n/2),unit=Array(D).fill(0);
  let g=[unit.slice(),unit.slice()],q=[unit.slice(),unit.slice()],projH=unit.slice(),signedH=unit.slice();
  let height=[],delay=[];
  function neg(a,b,c,d){return id(mod(-a),mod(-b),mod(-c),mod(-d));}
  for(let k=0;k<=m;k++){let u=dist[id(1,k,0,1)],v=dist[neg(1,k,0,1)];height.push(Math.min(u,v));delay.push(v-Math.min(u,v));}
  for(let h=0;h<N;h++){let x=h%n,i=(h-x)/n,a=aa[i],c=cc[i],b=mod(-vv[i]+x*a),d=(uu[i]+x*c)%n;
    let nh=neg(a,b,c,d),e=dist[h],ee=Math.min(e,dist[nh]);
    let near=[[c,d,mod(-a),mod(-b)],[mod(a-c),mod(b-d),c,d]];
    for(let j=0;j<2;j++){let u=near[j], f=dist[id(...u)], ff=Math.min(f,dist[neg(...u)]);if(e<f)g[j][e]++;if(!j&&e===f)signedH[e]++;
      if(h<nh){if(ee<ff)q[j][ee]++;if(!j&&ee===ff)projH[ee]++;}}
  }
  let A=delay.lastIndexOf(2),B=delay.reduce((l,v,i)=>v>0?i:l,-1);
  if(A<0||B<A||delay.some((v,i)=>v!==(i<=A?2:i<=B?1:0)))throw Error('bad cutoff');
  let delta=[unit.slice(),unit.slice()];for(let i=0;i<=A;i++){let w=i===0||(2*i===n)?1:2;delta[0][i]-=w;delta[0][i+1]+=w;}
  for(let i=A+1;i<=B;i++)delta[0][i]+=2*i===n?1:2;
  delta[1][0]--;delta[1][1]--;
  let shape;
  if(A===B){if(B<m){delta[1][B+1]+=2;shape='double-shift';}else{delta[1][m]++;delta[1][m+1]++;shape='split-end';}}
  else if(B===m){delta[1][m]++;shape='single-end';}
  else if(height[B+1]===B){delta[1][B]+=2;shape='last-flat';}
  else if(height[B+1]===B+1){shape='last-rise';}
  else throw Error('unexpected height');
  for(let j=0;j<2;j++)for(let d=0;d<D;d++){if(g[j][d]!==2*q[j][d]+delta[j][d])throw Error('strict-sector discrepancy '+[n,j,d]);if(d>=3&&d+1<D&&(g[j][d+1]>g[j][d]+g[j][d-1]||q[j][d+1]>q[j][d]+q[j][d-1]))throw Error('Fibonacci discrepancy');}
  for(let d=0;d<D;d++)if(signedH[d]!==2*projH[d]-(d>A&&d<=B?(2*d===n?2:4):0))throw Error('bisector');
  return {n,A,B,shape,S:g[0].filter((v,i)=>v||i===0),T:g[1].filter((v,i)=>v||i===0)};
}
const rows=[];
for(let n=3;n<=Number(process.argv[2]||129);n++){let {n:k,A,B,shape}=checkMarkedRecurrences(n);rows.push([k,A,B,shape]);}
console.log('n,A,B,T_correction');
for(const x of rows)console.log(x.join(','));
