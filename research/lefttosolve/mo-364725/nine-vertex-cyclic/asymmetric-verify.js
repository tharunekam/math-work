function replayNeighborhood(seed, searches) {
  const verts = Array.from({length:9},(_,i)=>i);
  const faces = (size,prefix=[],out=[])=>{
    if(!size) {out.push(prefix);return out;}
    for(let i=prefix.length?prefix.at(-1)+1:0;i<=9-size;i++) faces(size-1,[...prefix,i],out);
    return out;
  };
  const edges=faces(2), tris=faces(3), tets=faces(4);
  const faceMask=f=>f.reduce((m,i)=>m|(1<<i),0);
  const index=fs=>new Map(fs.map((f,i)=>[faceMask(f),i]));
  const triIndex=index(tris),edgeIndex=index(edges);
  const binaryColumn=(f,ids)=>f.reduce((s,v)=>s|(1n << BigInt(ids.get(faceMask(f)^(1<<v)))),0n);
  const top=tets.map(f=>binaryColumn(f,triIndex)), lower=tris.map(t=>binaryColumn(t,edgeIndex));
  const sides=tets.map(f=>f.map(v=>triIndex.get(faceMask(f)^(1<<v))));
  const bit=tets.map((_,j)=>1n<<BigInt(j));
  const rows=tris.map(()=>0n);
  for(let t=0;t<tets.length;t++) for(const i of sides[t]) rows[i]|=bit[t];
  const charts=verts.map(v=>rows.filter((_,i)=>!tris[i].includes(v)));
  function triangular(forced) {
    for(const rs of charts) {
      let x=forced;
      while(x) {
        const old=x;
        for(const b of rs) {
          const v=x&b;
          if(v && !(v&(v-1n))) x^=v;
        }
        if(x===old)break;
      }
      if(!x)return true;
    }
    return false;
  }
  function augment(basis,x) {
    while(x) {
      const k=x & -x, p=basis.get(k);
      if(!p) {basis.set(k,x);return k;}
      x ^= p;
    }
    return 0n;
  }
  const identifier = (d,a)=>d.slice().sort((x,y)=>x-y).join(".")+"/"+a.join(".");
  const expected=new Set(searches.map(([d,a])=>identifier(d,a)));
  const src=seed.slice().sort((a,b)=>a-b);
  const possible=tets.map((_,i)=>i).filter(t=>!src.includes(t));
  let count=0,units=0,excluded=0,remaining=0;
  for(let h=0;h<src.length;h++) for(let j=-1;j<h;j++) {
    const del=j<0?[src[h]]:[src[j],src[h]];
    const base=src.filter(t=>!del.includes(t));
    const b3=new Map(), b2=new Map(), deg=new Uint8Array(84);
    let forced=0n, support=0, topSize=0;
    function append(t) {
      forced|=bit[t];topSize++;
      let r=augment(b3,top[t]), extra=[];
      for(const i of sides[t]) {
        if(deg[i]++!==0) continue;
        support++;
        const e=augment(b2,lower[i]);
        if(e)extra.push(e);
      }
      return [r,extra];
    }
    function undo(t,receipt) {
      forced^=bit[t];topSize--;
      if(receipt[0])b3.delete(receipt[0]);
      for(const e of receipt[1])b2.delete(e);
      for(const i of sides[t])if(--deg[i]===0)support--;
    }
    for(const t of base)append(t);
    function check(add) {
      count++;
      if(b3.size<topSize || support-b2.size>topSize) {excluded++;return;}
      if(triangular(forced)) {units++;return;}
      if(!expected.delete(identifier(del,add))) throw Error("unreported signed case");
      remaining++;
    }
    check([]);
    for(let a=0;a<possible.length;a++) {
      const u=possible[a], first=append(u);
      check([u]);
      for(let b=a+1;b<possible.length;b++) {
        const v=possible[b], second=append(v);
        check([u,v]);undo(v,second);
      }
      undo(u,first);
    }
  }
  if(expected.size || count!==2637810) throw Error("replay omitted a case");
  return {count,units,excluded,remaining};
}

function certificateReader() {
  const encode = vs => vs.reduce((s,v)=>s+(1<<v),0);
  const triples=[], tetrahedra=[];
  for(let i=0;i<9;i++) for(let j=i+1;j<9;j++) for(let k=j+1;k<9;k++) {
    triples.push(encode([i,j,k]));
    for(let l=k+1;l<9;l++) tetrahedra.push(encode([i,j,k,l]));
  }
  function signedColumn(tet) {
    const t=tetrahedra[tet], c=new Int8Array(84);
    let parity=1;
    for(let v=0;v<9;v++) if(t & 1<<v) {
      const i=triples.indexOf(t^(1<<v));c[i]=parity;parity=-parity;
    }
    return c;
  }
  const all=tetrahedra.map((_,i)=>signedColumn(i));
  const mod=(n,p)=>(n%p+p)%p;
  function inverse(a,p) {
    let u=1,v=0,m=p;
    while(m) {const k=Math.floor(a/m); [a,m]=[m,a-k*m];[u,v]=[v,u-k*v];}
    return mod(u,p);
  }
  function columnRank(ids,p) {
    const basis=new Array(84);
    let rank=0;
    for(const id of ids){
      const c=Array.from(all[id],x=>mod(x,p));
      for(let k=83;k>=0;k--) if(c[k]) {
        const b=basis[k], a=c[k];
        if(!b) {
          const u=inverse(a,p);
          basis[k]=c.map(x=>x*u%p);
          rank++; break;
        }
        for(let j=0;j<=k;j++) c[j]=mod(c[j]-a*b[j],p);
      }
    }
    return rank;
  }
  function determinantMod(ids,rows,p) {
    const a=ids.map(id=>rows.map(i=>mod(all[id][i],p)));
    let d=1;
    for(let j=0;j<a.length;j++) {
      let i=j;while(i<a.length&&!a[i][j])i++;
      if(i===a.length)return 0;
      if(i!==j){[a[j],a[i]]=[a[i],a[j]];d=mod(-d,p);}
      const u=inverse(a[j][j],p);
      d=d*a[j][j]%p;
      for(i=j+1;i<a.length;i++) if(a[i][j]) {
        const v=(a[i][j]*u)%p;
        for(let k=j;k<a.length;k++) a[i][k]=mod(a[i][k]-v*a[j][k],p);
      }
    }
    return d;
  }
  const moduli=[65521,65519,65497];
  for(const p of moduli)
    for(let i=2;i*i<=p;i++) if(!(p%i)) throw Error("invalid CRT modulus");
  let checked=0;
  function verifyCase(ids,cert) {
    checked++;
    if(cert[0].startsWith("top_")) {
      const p=Number(cert[0].slice(4));
      if(p!==3 && p!==5) throw Error("unexpected obstruction prime");
      const r=columnRank(ids,p);
      if(r!==cert[1] || !(r<ids.length)) throw Error("invalid raw top dependence");
    } else if(cert[0]==="unit") {
      const [_,v,loc]=cert;
      const physical=triples.map((t,i)=>[t,i]).filter(([t,i])=>!(t & 1<<v)).map(([t,i])=>i);
      const rows=loc.map(i=>physical[i]);
      if(rows.length!==ids.length || new Set(rows).size!==ids.length) throw Error("invalid row set");
      if(moduli.reduce((a,b)=>a*b,1)<=2**(ids.length+1))throw Error("Hadamard bound inadequate");
      let expected=null;
      for(const p of moduli) {
        const d=determinantMod(ids,rows,p), sign=d===1?1:d===p-1?-1:0;
        if(!sign || (expected!==null && sign!==expected)) throw Error("CRT determinant not a unit");
        expected=sign;
      }
    } else throw Error("unsupported residual classification "+cert[0]);
  }
  return {verifyCase,count:()=>checked};
}

if (require.main === module) {
  const fs = require("node:fs");
  const signedSearch = require("./asymmetric-signed.js");
  const input = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  const auditor = certificateReader();
  const counts = [];
  for (const row of input) {
    const replay = replayNeighborhood(row.seed, row.residual);
    for (let i = 0; i < row.residual.length; i += 1500) {
      const part = row.residual.slice(i, i + 1500);
      const result = signedSearch(row.seed, part, row.p === 7 ? 3 : 5, auditor.verifyCase);
      if (result.unresolved.length) throw Error("unresolved signed case");
    }
    counts.push({seed: row.p, replay});
  }
  if (auditor.count() !== 12012) throw Error("unexpected residual total");
  console.log(JSON.stringify({counts, signedCasesChecked: auditor.count()}));
}
