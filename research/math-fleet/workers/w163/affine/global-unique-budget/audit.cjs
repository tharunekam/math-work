const result = (function auditGlobal(){
  const C={sets:0,splits:0,planes:0,tetrahedra:0,blocks:0,triangleChecks:0,exceptional:0,flatBlocks:0,lightEdges:0,pivotChecks:0,nonzeroDelta:0,positiveLoss:0,m4heavy:0,m5heavy:0,m6heavy:0,maxDelta:0};
  function ck(x,msg){if(!x)throw Error(msg);}
  const R=(n,d=1)=>[BigInt(n),BigInt(d)],add=(x,y)=>[x[0]*y[1]+y[0]*x[1],x[1]*y[1]],mul=(x,y)=>[x[0]*y[0],x[1]*y[1]],neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),le=(x,y)=>x[0]*y[1]<=y[0]*x[1];
  function rank(rows){const basis=new Map();for(let r of rows){while(r){const p=r&-r;if(basis.has(p))r^=basis.get(p);else{basis.set(p,r);break;}}}return basis;}
  function append(map,k,v){if(!map.has(k))map.set(k,[]);map.get(k).push(v);}
  const key=(a,b,c)=>[a^b,a^c,b^c].sort((x,y)=>x-y).join(",");
  function info(X){
    const dirs=new Map(),planes=new Map(),n=X.length;
    for(let i=0;i<n;i++)for(let j=0;j<i;j++){const a=X[i]^X[j];dirs.set(a,(dirs.get(a)||0)+1);}
    for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){const t=key(X[i],X[j],X[k]);if(!planes.has(t))planes.set(t,planes.size);}
    const drows=[...planes.keys()].map(t=>t.split(",").reduce((v,a)=>v^(1n<<BigInt(a)),0n));
    const wrows=[];for(let i=1;i<n;i++)for(let j=1;j<i;j++)for(let k=1;k<j;k++){
      let a=X[0],b=X[i],c=X[j],d=X[k];wrows.push([key(a,b,c),key(a,b,d),key(a,c,d),key(b,c,d)].reduce((v,t)=>v^(1n<<BigInt(planes.get(t))),0n));
    }
    const delta=planes.size-rank(drows).size-rank(wrows).size;
    ck(delta>=0,"negative delta");C.planes+=planes.size;C.tetrahedra+=wrows.length;
    return {dirs,planes,delta,u:[...dirs.values()].filter(x=>x===1).length};
  }
  let seed=0x28b73fa1;function rand(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;}
  function recurse(X,forced=-1){
    const A=info(X),n=X.length;if(n===1)return {...A,dsum:0,N1:0,Lsum:0,loss:0,Q:0};
    const choices=[];for(let bit=0;bit<8;bit++)if(X.some(x=>x&(1<<bit))&&X.some(x=>!(x&(1<<bit))))choices.push(bit);
    const bit=1<<(forced>=0?forced:choices[rand(choices.length)]);
    const B=X.filter(x=>!(x&bit)),D=X.filter(x=>x&bit).map(x=>x^bit);
    ck(B.length&&D.length,"split");const b=recurse(B),c=recurse(D);
    const J=[...b.dirs.keys()].filter(a=>c.dirs.has(a)),j1=J.filter(a=>b.dirs.get(a)===1&&c.dirs.get(a)===1).length;
    const mixed=J.filter(a=>(b.dirs.get(a)===1)!==(c.dirs.get(a)===1)).length;
    const I=[...b.planes.keys()].filter(t=>c.planes.has(t));const rp=rank(I.map(t=>t.split(",").reduce((v,a)=>v^(1n<<BigInt(a)),0n)));
    const d=J.length-rp.size,free=new Set(J.filter(a=>!rp.has(1n<<BigInt(a))));
    ck(free.size===d,"free-coordinate count");const loss=d-(A.delta-b.delta-c.delta);ck(loss>=0,"negative loss");if(loss)C.positiveLoss++;
    const blocks=new Map(),T=new Map(),edges=new Map();
    for(const x of B)for(const y of D)append(blocks,x^y,x);
    for(const [s,Y] of blocks){
      const E=[];for(let i=0;i<Y.length;i++)for(let j=0;j<i;j++){const a=Y[i]^Y[j];E.push(a);if(!T.has(a))T.set(a,new Set());T.get(a).add(s);}edges.set(s,E);
    }
    const light=a=>b.dirs.get(a)===1&&c.dirs.get(a)===1;
    for(const a of J)ck(T.get(a).size>=(light(a)?2:4),"direction coverage");
    let n1=0,ls=0,sumA=R(0),sumP=R(0),sumPivot=R(0);
    for(const [s,Y] of blocks){
      const m=Y.length,E=edges.get(s),ED=new Set(E),ell=E.filter(light).length;ls+=ell;C.lightEdges+=ell;
      if(m===1){n1++;continue;}
      const flat=ED.size<E.length;C.blocks++;if(flat)C.flatBlocks++;if(!ell&&m===4)C.m4heavy++;if(!ell&&m===5)C.m5heavy++;if(!ell&&m===6)C.m6heavy++;
      const F=[...ED].filter(a=>free.has(a));ck(F.length<=m-1-Number(flat),"local pivot dimension");C.pivotChecks++;
      let pv=R(0);for(const a of F)pv=add(pv,R(1,T.get(a).size));sumPivot=add(sumPivot,pv);
      const P=R(m-1-Number(flat)+ell,4);ck(le(pv,P),"weighted pivot bound");sumP=add(sumP,P);
      let V,ex=0,tr=0;
      if(m===2)V=R(1+ell,4);
      else{
        let L=R(3,4);for(let i=4;i<=m;i++)L=add(L,R(1,i));
        let sumTri=R(0);
        for(let i=0;i<m;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
          const a=Y[i]^Y[j],b1=Y[i]^Y[k],c1=Y[j]^Y[k],ts=[T.get(a),T.get(b1),T.get(c1)];
          const u=(...sets)=>new Set(sets.flatMap(t=>[...t])).size;
          const sizes=[u(ts[0],ts[1]),u(ts[0],ts[2]),u(ts[1],ts[2]),u(...ts)];
          const actual=sub(add(add(R(1,sizes[0]),R(1,sizes[1])),R(1,sizes[2])),R(1,sizes[3]));
          const q=[a,b1,c1].filter(light).length;ck(le(actual,R(3+q,6)),"triangle deficit");
          if(!q){const exceptional=sizes[3]===4;if(exceptional){ex++;C.exceptional++;}else ck(le(actual,R(9,20)),"nonexceptional deficit");}
          sumTri=add(sumTri,actual);tr++;C.triangleChecks++;
        }
        V=add(sub(L,R(1,4)),R(ell,m*(m-1)));
        if(!ell){V=sub(V,R(tr-ex,20*tr));ck(3*ex<=2*E.length,"exceptional edge incidence");if(!flat)ck(3*ex<=E.length,"exceptional no flat");
          if(m===4&&!flat)ck(ex<=1,"four exceptional");
          if(m===5)ck(ex<=(flat?4:2),"five exceptional");
        }
        const exact=add(mul(sumTri,R(1,tr)),sub(L,R(3,4)));
        ck(le(exact,V),"local expected rank cost");
      }
      sumA=add(sumA,V);
      ck(le(mul(add(mul(R(14),V),P),R(1,15)),R(11*(m+ell),60)),"combined local cost");
    }
    ck(le(sumPivot,R(d))&&le(R(d),sumPivot),"exact pivot budget");ck(le(R(d),sumA)&&le(R(d),sumP),"split local rank budget");
    ck(ls===2*j1&&A.u===b.u+c.u+n1-2*j1-mixed,"unique direction conservation");
    const Q=b.Q+c.Q+B.length*D.length,dsum=b.dsum+c.dsum+d,N1=b.N1+c.N1+n1,Lsum=b.Lsum+c.Lsum+ls,Ltot=b.loss+c.loss+loss;
    ck(Q===n*(n-1)/2&&Lsum<=N1-A.u,"tree unique budget");ck(dsum===A.delta+Ltot,"tree loss identity");ck(60*dsum+11*A.u<=11*Q,"global coefficient");
    C.splits++;return {...A,dsum,N1,Lsum,loss:Ltot,Q};
  }
  function run(X,forced=-1){const a=recurse(X,forced);C.sets++;if(a.delta)C.nonzeroDelta++;C.maxDelta=Math.max(C.maxDelta,a.delta);}
  for(let mask=1;mask<256;mask++)run(Array.from({length:8},(_,i)=>i).filter(i=>mask>>i&1));
  for(let k=0;k<1800;k++){const size=1<<(4+rand(3));const arr=Array.from({length:size},(_,i)=>i);for(let i=arr.length-1;i>0;i--){const j=rand(i+1);[arr[i],arr[j]]=[arr[j],arr[i]];}run(arr.slice(0,Math.min(size,3+rand(18))));}
  for(let h=1;h<=3;h++)for(let b=1;b<=3;b++)for(let c=1;c<=3;c++){
    const B=[],D=[];for(let i=0;i<b;i++)for(let j=0;j<(1<<h);j++)B.push((i<<h)|j);for(let i=0;i<c;i++)for(let j=0;j<(1<<h);j++)D.push(128|((i<<h)<<2)|j);
    if(B.length+D.length<=32)run([...B,...D],7);
  }
  return C;
})();
console.log(JSON.stringify(result));
