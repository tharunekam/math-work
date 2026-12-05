function checkTwoPolygons() {
  const cyclotomics = new Map();

  function quotient(poly, divisor) {
    const remainder = poly.slice();
    const result = Array(poly.length-divisor.length+1).fill(0n);
    for (let i=result.length-1; i>=0; i--) {
      const coefficient = remainder[i+divisor.length-1];
      result[i] = coefficient;
      for (let j=0; j<divisor.length; j++) remainder[i+j] -= coefficient*divisor[j];
    }
    if (remainder.some(x => x !== 0n)) throw Error("inexact polynomial quotient");
    return result;
  }

  function cyclotomic(n) {
    if (cyclotomics.has(n)) return cyclotomics.get(n);
    let poly = Array(n+1).fill(0n);
    poly[0] = -1n;
    poly[n] = 1n;
    for (let k=1; k<n; k++) if (n%k === 0) poly = quotient(poly, cyclotomic(k));
    cyclotomics.set(n, poly);
    return poly;
  }

  function arithmetic(n) {
    const modulus = cyclotomic(n);
    const degree = modulus.length-1;
    const zeros = () => Array(degree).fill(0n);
    const scalar = x => { const a=zeros(); a[0]=BigInt(x); return a; };
    const add = (a,b) => a.map((x,i) => x+b[i]);
    const sub = (a,b) => a.map((x,i) => x-b[i]);
    const equal = (a,b) => a.every((x,i) => x === b[i]);
    function reduce(c) {
      for (let k=c.length-1; k>=degree; k--) {
        if (c[k] !== 0n) for (let i=0; i<degree; i++) c[k-degree+i] -= c[k]*modulus[i];
      }
      return c.slice(0,degree);
    }
    function mul(a,b) {
      const c=Array(2*degree-1).fill(0n);
      for (let i=0; i<degree; i++) if (a[i] !== 0n)
        for (let j=0; j<degree; j++) if (b[j] !== 0n) c[i+j] += a[i]*b[j];
      return reduce(c);
    }
    const roots=[];
    for (let i=0;i<n;i++) {
      const c=Array(Math.max(degree,i+1)).fill(0n);
      c[i]=1n;
      roots.push(reduce(c));
    }
    const cosine = e => add(roots[e%n],roots[(n-e%n)%n]);

    // A nonzero residue rules out a zero algebraic integer. Every zero test
    // that survives this inexpensive filter is repeated exactly.
    function prime(p) {
      for (let k=2; k*k<=p; k++) if (p%k === 0) return false;
      return p>=2;
    }
    let p=n*Math.ceil(3000/n)+1;
    while (!prime(p)) p+=n;
    function pow(x,k) {
      let value=1;
      while (k>0) {
        if (k%2 === 1) value=value*x%p;
        x=x*x%p;
        k=Math.floor(k/2);
      }
      return value;
    }
    let z=2;
    for (;z<p;z++) {
      if (pow(z,n)!==1) continue;
      let primitive=true;
      for (let k=1;k<n;k++) if (n%k===0 && pow(z,k)===1) { primitive=false; break; }
      if (primitive) break;
    }
    if (z===p) throw Error("no primitive residue");
    const residue = x => {
      let value=0;
      for (let i=x.length-1;i>=0;i--) value=(value*z+Number(x[i]%BigInt(p)))%p;
      return (value+p)%p;
    };
    if (residue(modulus)!==0) throw Error("cyclotomic reduction failed");
    return {scalar,add,sub,equal,mul,cosine,residue,p,z};
  }

  const checks=[];
  for (let n=3;n<=25;n++) {
    const {scalar,add,sub,equal,mul,cosine,residue,p,z}=arithmetic(2*n);
    const zero=scalar(0), one=scalar(1), two=scalar(2);
    for (let m=1;m<=n;m++) {
      if (n%m!==0 || n+m<5 || (m!==n && n>9)) continue;
      for (const phase of [0,1]) {
        const record={n,m,phase,prime:p,primitive_root:z,monic_quadratics:0,linear_comparisons:0,exact_specializations:0,
          witnesses:[],generic_minimum:Infinity,special_minimum:null,failed:[],uniform_witnesses:0,requires_branch:0,largest_witness_incidence:0,branches:[]};
        const orientations=m===n?[[n,m]]:[[n,m],[m,n]];
        for (const [fixed,variable] of orientations) {
          // Degree at most two in the radius of the variable polygon.
          const labels=[], inner=[], cross=[];
          for (let k=1;k<=Math.floor(fixed/2);k++) {
            const d=sub(two,cosine(2*k*(n/fixed)));
            inner.push(d);
            labels.push([zero,zero,d,k*2===fixed?fixed/2:fixed]);
          }
          for (let k=1;k<=Math.floor(variable/2);k++) {
            const d=sub(two,cosine(2*k*(n/variable)));
            labels.push([d,zero,zero,k*2===variable?variable/2:variable]);
          }
          const folded=new Map();
          for (let j=0;j<n;j++) {
            const e=(2*j+phase)%(2*n), h=Math.min(e,2*n-e);
            folded.set(h,(folded.get(h)||0)+m);
          }
          for (const [e,count] of folded) {
            const c=cosine(e);
            cross.push(c);
            labels.push([one,sub(zero,c),one,count]);
          }
          if (labels.reduce((s,l)=>s+l[3],0)!==(n+m)*(n+m-1)/2) throw Error("wrong edge count");
          for (const chord of inner) for (const c of cross) {
            // r²-c*r+constant=0 is monic, so every polynomial label has
            // a unique linear remainder A*r+B for this comparison.
            record.monic_quadratics++;
            const constant=sub(one,chord);
            const groups=new Map();
            for (const [id,[quadratic,linear,term,count]] of labels.entries()) {
              const a=add(mul(quadratic,c),linear), b=sub(term,mul(quadratic,constant));
              const key=a.join(",")+";"+b.join(",");
              if (groups.has(key)) groups.get(key).count+=count;
              else groups.set(key,{a,b,ma:residue(a),mb:residue(b),count,id});
            }
            const forms=[...groups.values()], mc=residue(c), mh=residue(constant);
            const generic=forms.filter(f=>f.count<=n+m).length;
            record.generic_minimum=Math.min(record.generic_minimum,generic);
            const neighbors=forms.map((_,i)=>new Set([i]));
            let countedRoots=[];
            function remember(num,den) {
              if (countedRoots.some(([a,b])=>equal(mul(a,den),mul(b,num)))) return false;
              countedRoots.push([num,den]);
              return true;
            }
            for (let i=1;i<forms.length;i++) for(let j=0;j<i;j++) {
              const f=forms[i],g=forms[j];
              record.linear_comparisons++;
              const u=g.mb-f.mb, v=f.ma-g.ma;
              if ((u*u-mc*u*v+mh*v*v)%p!==0) continue;
              const num=sub(g.b,f.b), den=sub(f.a,g.a);
              if (equal(den,zero)) continue;
              if (!equal(add(sub(mul(num,num),mul(c,mul(num,den))),mul(constant,mul(den,den))),zero)) continue;
              if (equal(num,zero)||equal(num,den)||equal(num,sub(zero,den))) continue;
              neighbors[i].add(j); neighbors[j].add(i);
              if (!remember(num,den)) continue;
              record.exact_specializations++;
              const values=new Map();
              for (const f of forms) {
                const key=add(mul(f.a,num),mul(f.b,den)).join(",");
                values.set(key,(values.get(key)||0)+f.count);
              }
              const rare=[...values.values()].filter(count=>count<=n+m).length;
              record.special_minimum=Math.min(record.special_minimum??Infinity,rare);
              if (rare<2) record.failed.push({kind:"special",fixed,variable,num:num.map(String),den:den.map(String),rare});
            }
            const conservative=forms.map((_,i)=>new Set([i]));
            const mode=(f,g)=>{
              const d=g.mb-f.mb, v=f.ma-g.ma;
              if ((d*d-mc*d*v+mh*v*v)%p!==0) return 1;
              if (v%p!==0) {
                const den=sub(f.a,g.a),num=sub(g.b,f.b);
                if (equal(num,zero)) return 2;
                if (equal(num,den)) return 3;
                if (equal(num,sub(zero,den))) return 4;
              }
              return 0;
            };
            for(let i=1;i<forms.length;i++) for(let j=0;j<i;j++)
              if(!mode(forms[i],forms[j])){conservative[i].add(j);conservative[j].add(i);}
            // First allow even the excluded radius ratios. Many witnesses
            // already have enough spare edge capacity to cover them.
            const unrestricted=forms.map((_,i)=>new Set([i]));
            for(let i=1;i<forms.length;i++) for(let j=0;j<i;j++)
              if(mode(forms[i],forms[j])!==1){unrestricted[i].add(j);unrestricted[j].add(i);}
            let witness=null;
            let pure=false;
            for(const [matrix,isPure] of [[unrestricted,true],[conservative,false]]) {
              const eligible=matrix.map((ns,i)=>[i,[...ns].reduce((sum,j)=>sum+forms[j].count,0)]).filter(x=>x[1]<=n+m);
              for(const [i,a] of eligible) for(const [j,b] of eligible)
                if(i<j&&!matrix[i].has(j)&&(!witness||a+b<witness[2])) witness=[i,j,a+b];
              if(witness){pure=isPure;break;}
            }
            if(witness) {
              const [i,j]=witness;
              record.witnesses.push([fixed,inner.indexOf(chord),cross.indexOf(c),forms[i].id,forms[j].id,pure?1:0]);
              record.uniform_witnesses++;
              record.largest_witness_incidence=Math.max(record.largest_witness_incidence,witness[2]);
            } else {record.requires_branch++;record.branches.push([fixed,variable,inner.indexOf(chord),cross.indexOf(c)]);}
            if (generic<2) record.failed.push({kind:"generic",fixed,variable,generic});
          }
        }
        checks.push(record);
      }
    }
  }
  return checks;
}

const result = checkTwoPolygons();
console.log(JSON.stringify(result, null, 2));
if (result.some(row => row.failed.length || row.requires_branch)) process.exitCode = 1;
