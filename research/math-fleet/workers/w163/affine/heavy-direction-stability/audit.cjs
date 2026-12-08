const result = (function audit() {
  const counts={cases:0,gridCells:0,occurrences:0,rectangles:0,heavySmall:0,isolated:0,isolatedRankChecks:0,twoFiber:0,threeFiber:0,orderChecks:0,strict:0,quadraticExamples:0};
  function ck(x,msg){if(!x)throw Error(msg);}
  function rank(rows){const basis=new Map();for(let r of rows){while(r){const p=r&-r;if(basis.has(p))r^=basis.get(p);else{basis.set(p,r);break;}}}return basis.size;}
  function add(map,k,v){if(!map.has(k))map.set(k,[]);map.get(k).push(v);}
  let seed=0x5b210bdf;
  function rand(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}
  function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
  function run(B,C,ordered=false,example=false){
    const b=B.length,c=C.length,N=b*c,blocks=new Map(),dirs=new Map(),rects=new Map();
    for(let i=0;i<b;i++)for(let j=0;j<c;j++)add(blocks,B[i]^C[j],{i,j,k:i*c+j});
    for(const [s,X] of blocks)for(let i=0;i<X.length;i++)for(let j=0;j<i;j++){
      const u=X[j],v=X[i],a=B[u.i]^B[v.i];
      const key=[Math.min(u.i,v.i),Math.max(u.i,v.i),Math.min(u.j,v.j),Math.max(u.j,v.j)].join(",");
      const o={s,a,key,row:(1n<<BigInt(u.k))^(1n<<BigInt(v.k))};
      add(dirs,a,o);add(rects,key,o);
    }
    const r0=[],rs=[],projs=[],isodir=new Map(),isokey=new Map();
    for(const [key,O] of rects){ck(O.length===2&&O[0].s!==O[1].s,"rectangle alignment");r0.push(O[0].row^O[1].row);if(O.every(o=>blocks.get(o.s).length===2)){isokey.set(key,isokey.size);add(isodir,O[0].a,key);}}
    for(const O of dirs.values())for(let i=1;i<O.length;i++){
      rs.push(O[i].row^O[0].row);
      const u=isokey.has(O[i].key)?1n<<BigInt(isokey.get(O[i].key)):0n;
      const v=isokey.has(O[0].key)?1n<<BigInt(isokey.get(O[0].key)):0n;projs.push(u^v);
    }
    const R0=rank(r0),R=rank(rs),S=N-blocks.size;
    let iso=0,heavyIso=0;
    for(const [a,K] of isodir){const total=dirs.get(a).length/2;iso+=K.length-(K.length===total?1:0);if(total>1)heavyIso+=K.length;}
    ck(rank(projs)===iso&&R-R0>=iso&&2*iso>=heavyIso,"isolated quotient");counts.isolatedRankChecks++;
    let n1=0,large=0,heavy=0,m2=0,m3=0,largest=1;
    const byblock=new Map();for(const O of dirs.values())for(const o of O)add(byblock,o.s,o);
    for(const [s,X] of blocks){
      const m=X.length;largest=Math.max(largest,m);if(m===1)n1++;if(m===2)m2++;if(m===3)m3++;if(m>=5)large+=m;
      if(m>=2&&m<=4){const O=byblock.get(s),o=O.find(o=>dirs.get(o.a).length>2);if(o){
        heavy++;const T=[...new Set(dirs.get(o.a).map(o=>o.s))];ck(T.length>=4,"heavy distinct blocks");
        const D=new Set(O.map(e=>s^e.a));const t=T.find(t=>t!==s&&t!==(s^o.a));ck(t!==undefined&&D.size<=6,"extra block");
        const A=O.filter(e=>(s^e.a)===t).map(e=>e.row);
        ck(rank([...A,o.row])===rank(A)+1,"matching event increases rank");
      }}
    }
    let den=2800n;for(let i=1;i<=largest;i++){const k=BigInt(i);den=den/gcd(den,k)*k;}
    let bound=0n;
    for(const X of blocks.values()){const m=X.length;if(m===2)bound+=den/2n;else if(m>=3){bound+=3n*den/4n;for(let i=4;i<=m;i++)bound+=den/BigInt(i);}}
    ck(BigInt(S-R)*den<=bound-BigInt(heavy)*den/56n,"improved rank bound");
    ck(BigInt(S-R)*den<=BigInt(N)*den/4n-BigInt(n1)*den/4n-BigInt(large)*den/100n-BigInt(heavy)*den/56n,"stability bound");
    if(largest<=2){ck(R0===m2/2&&R===m2-dirs.size&&R-R0===m2/2-dirs.size,"exact two-fiber");counts.twoFiber++;}
    if(largest<=3){
      const adj=new Map();for(const O of rects.values()){add(adj,O[0].s,O[1].s);add(adj,O[1].s,O[0].s);}
      const seen=new Set();let c3=0;for(const s of adj.keys())if(!seen.has(s)){const Q=[s];seen.add(s);let full=true;for(let j=0;j<Q.length;j++){const u=Q[j];if(blocks.get(u).length!==3)full=false;for(const v of adj.get(u))if(!seen.has(v)){seen.add(v);Q.push(v);}}if(full)c3++;}
      ck(R0===rects.size-c3,"exact three-fiber rectangle rank");counts.threeFiber++;
    }
    if(ordered){const ord=[...blocks.keys()];for(let i=ord.length-1;i>0;i--){const j=rand(i+1);[ord[i],ord[j]]=[ord[j],ord[i]];}
      const pos=new Map(ord.map((s,i)=>[s,i]));let lower=0,lower0=0;
      for(const [s,O] of byblock){lower+=rank(O.filter(o=>dirs.get(o.a).some(v=>pos.get(v.s)>pos.get(s))).map(o=>o.row));lower0+=rank(O.filter(o=>pos.get(s^o.a)>pos.get(s)).map(o=>o.row));}
      ck(lower<=R&&lower0<=R0&&lower>=lower0,"order rank");counts.orderChecks++;
    }
    if(example){ck(largest===2&&n1===0&&dirs.size===1&&R-R0===N/4-1,"sharp shared line");counts.quadraticExamples++;}
    counts.cases++;counts.gridCells+=N;counts.occurrences+=rs.length+dirs.size;counts.rectangles+=rects.size;counts.heavySmall+=heavy;counts.isolated+=isokey.size;if(R>R0)counts.strict++;
  }
  for(let x=1;x<16;x++)for(let y=1;y<16;y++)run([0,1,2,3].filter(i=>x>>i&1),[0,1,2,3].filter(i=>y>>i&1),true);
  for(let k=0;k<2400;k++){let n=1<<(3+rand(3));let B=[],C=[];const p=1+rand(7),q=1+rand(7);for(let i=0;i<n;i++){if(rand(8)<p)B.push(i);if(rand(8)<q)C.push(i);}if(B.length&&C.length)run(B,C,true);}
  for(let x=1;x<=4;x++)for(let y=1;y<=4;y++){const B=Array.from({length:2*x},(_,i)=>i),C=Array.from({length:2*y},(_,i)=>((i>>1)<<4)|(i&1));run(B,C,true,true);}
  return counts;
})();
console.log(JSON.stringify(result));
