import assert from "node:assert/strict";

function run(){
  const stats={orientations:0,squares:0,pureCosts:0,conversionChecks:0,lowerGiniChecks:0,quantilePrices:0,nonzeroMixed:0};
  const seq=n=>Array.from({length:n},(_,i)=>i),sum=a=>a.reduce((x,y)=>x+y,0),cube=x=>BigInt(Math.max(0,x))**3n;
  function price(l,n,h){return cube(8-l)-cube(-8-l)-cube(8-l-2*n*h)+cube(-8-l-2*n*h);}
  for(const [m,n] of [[2,2],[2,3],[3,3],[3,4]]){
    const ids=seq(m+n),left=seq(m),right=seq(n).map(i=>m+i);
    for(let mask=0;mask<2**(m*n);mask++){
      stats.orientations++;
      const w=ids.map(i=>1+(5*i+mask*7+mask*i)%4),dir=ids.map(()=>ids.map(()=>false));
      for(const i of left)for(const j of right){dir[i][j]=(mask>>(i*n+j-m)&1)===1;dir[j][i]=!dir[i][j];}
      const U=ids.map(i=>sum(ids.map(j=>dir[i][j]?w[j]:0))),faces=new Set(),cap=new Map();
      for(const i of left)for(const k of left)if(i<k)for(const j of right)for(const l of right)if(j<l&&dir[i][j]===dir[k][l]&&dir[i][j]!==dir[k][j]&&dir[i][j]!==dir[i][l]){
        const s=[i,j,k,l];stats.squares++;
        for(let a=0;a<4;a++){const f=s.filter((v,t)=>t!==a).sort((x,y)=>x-y).join(",");cap.set(f,(cap.get(f)||0)+w[s[a]]);if(a===(mask+i*k+2*j+l)%4)faces.add(f);}
      }
      const Ms=[0,0],Qs=[0,0];
      for(const key of faces){const a=key.split(",").map(Number),kind=a[1]<m?0:1,p=a.reduce((v,i)=>v*w[i],1);Ms[kind]+=p;Qs[kind]+=p*cap.get(key);}
      if(Ms[0]*Ms[1])stats.nonzeroMixed++;
      for(const [part,other,type] of [[right,left,1],[left,right,0]]){
        const B=sum(part.map(i=>w[i])),S=sum(other.map(i=>w[i]*U[i]*(B-U[i])));
        let pure=0,G=0,W=0;
        for(const i of part)for(const j of part)if(i<j){
          const x=sum(other.map(k=>dir[i][k]&&dir[k][j]?w[k]:0)),y=sum(other.map(k=>dir[j][k]&&dir[k][i]?w[k]:0));
          const c=w[i]*w[j];pure+=c*Math.min(x,y);G+=c*Math.abs(U[i]-U[j]);W+=c;
        }
        assert.equal(2*pure,S-G);stats.pureCosts++;
        assert.ok(Math.max(0,pure-Ms[type])**2<=W*Qs[1-type]);stats.conversionChecks++;
        for(const t of [2,4,7]){
          const es=part.map(i=>Math.max(0,U[i]-t)),rs=part.map(i=>Math.max(0,t-U[i])),H=Math.max(1,...es),R=Math.max(1,...rs);
          const T=sum(part.map((i,k)=>w[i]*es[k])),E=sum(part.map((i,k)=>w[i]*es[k]**2)),Z=sum(part.map((i,k)=>w[i]*rs[k])),D=sum(part.map((i,k)=>w[i]*rs[k]**2));
          const pe=R*(H*T-E),pr=H*(R*Z-D),cross=BigInt(Math.max(1,E))*BigInt(Math.max(1,D));
          const base=R*(B*E-T*T)+H*(B*D-Z*Z)+B*Math.min(pe,pr);
          const lo=BigInt(base)*cross+BigInt(Math.max(0,pe-pr)*Z*Z)*BigInt(Math.max(1,E))+BigInt(Math.max(0,pr-pe)*T*T)*BigInt(Math.max(1,D));
          assert.ok(BigInt(G*H*R)*cross>=lo);stats.lowerGiniChecks++;
          for(const [le,lr,ne,nr] of [[0,0,2,2],[-4,3,1,3],[5,-7,2,1],[8,8,3,2]]){
            const den=1536n*BigInt(ne*nr),cost=BigInt(B*(le*T+lr*Z+ne*E+nr*D))*den/8n;
            const free=BigInt(B*B)*(BigInt(nr)*price(le,ne,H)+BigInt(ne)*price(lr,nr,R));
            assert.ok(BigInt(G)*den<=cost+free);stats.quantilePrices++;
          }
        }
      }
    }
  }
  return stats;
}
console.log(JSON.stringify(run(),null,2));
