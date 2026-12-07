export function verifySat(c) {
  const left=c.p,right=c.q;
  const G=c.field.gs.map(([x,y])=>[BigInt(x),BigInt(y)]);
  const prime=n=>{for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>=2;};
  const mod=(a,p)=>(a%p+p)%p;
  function inv(a,p){let b=p,x=1,y=0;while(b){const k=Math.floor(a/b);[a,b]=[b,a-k*b];[x,y]=[y,x-k*y];}return mod(x,p);}
  function insert(basis,row,l) {
    let v=row.slice();
    for(const [i,t] of basis){const c=v[i];v=v.map((a,j)=>mod(a-c*t[j],l));}
    const i=v.findIndex(a=>a!==0);
    if(i<0)return false;
    const k=inv(v[i],l);basis.push([i,v.map(a=>a*k%l)]);return true;
  }
  const records=[];
  for(let l=3;l<=c.index;l+=2)if(prime(l))records.push({l,basis:[],witnesses:[]});
  const counts=[];
  for(let p=5;p<=20000&&records.some(o=>o.basis.length<3);p++) {
    if(!prime(p)||left*right%p===0||(right-left)%p===0)continue;
    const a=left%p,b=right%p,squares=new Uint8Array(p);
    for(let y=1;y<p;y++)squares[y*y%p]=1;
    let size=1;
    for(let x=0;x<p;x++){const t=mod((x*(x-a)%p)*(x-b),p);size+=t===0?1:2*squares[t];}
    if(counts.length<14)counts.push([p,size]);
    function add(P,Q){
      if(!P||!Q)return P||Q;
      const [x,y]=P,[v,w]=Q;let slope;
      if(x===v){if(mod(y+w,p)===0)return null;slope=mod(3*x*x-2*(a+b)*x+a*b,p)*inv(mod(2*y,p),p)%p;}
      else slope=mod(w-y,p)*inv(mod(v-x,p),p)%p;
      const X=mod(slope*slope+a+b-x-v,p);return [X,mod(slope*(x-X)-y,p)];
    }
    function mul(n,P){let Q=null;for(;n;n=Math.floor(n/2),P=add(P,P))if(n%2)Q=add(Q,P);return Q;}
    const gs=G.map(([x,y])=>[Number(x%BigInt(p)),Number(y%BigInt(p))]);
    for(const o of records) {
      const l=o.l;if(size%l||l===p||o.basis.length===3)continue;
      const image=gs.map(P=>mul(size/l,P)),first=image.find(Boolean);
      if(!first)continue;
      const table=new Map();let P=null;
      for(let i=0;i<l;i++,P=add(P,first))table.set(String(P),i);
      if(P||table.size!==l)throw Error('wrong finite order');
      const second=image.find(R=>!table.has(String(R))),X=[],Y=[];
      for(let R of image) {
        for(let j=0;j<l;j++){
          const x=table.get(String(R));
          if(x!==undefined){X.push(x);Y.push(j);break;}
          R=add(R,[second[0],mod(-second[1],p)]);
        }
      }
      if(X.length!==3)throw Error('incomplete finite row');
      const rows=second?[X,Y]:[X];
      let gain=false;for(const r of rows)if(insert(o.basis,r,l))gain=true;
      if(gain)o.witnesses.push([p,size,rows]);
    }
  }
  if(records.some(o=>o.basis.length!==3))throw Error('unsaturated direction');
  return {counts,witnesses:records.map(o=>[o.l,o.witnesses])};
}

export function heightBits(c){
  const p=BigInt(c.p),q=BigInt(c.q);
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
  function twice([n,d]){
    const N=(n*n-p*q*d*d)**2n,D=4n*n*d*(n-p*d)*(n-q*d),g=gcd(N,D);
    return[N/g,D/g];
  }
  return c.field.gs.map(row=>BigInt(row[0])).map(x=>{
    let P=[x,1n];for(let i=0;i<4;i++)P=twice(P);
    return P[0].toString(2).length;
  });
}
