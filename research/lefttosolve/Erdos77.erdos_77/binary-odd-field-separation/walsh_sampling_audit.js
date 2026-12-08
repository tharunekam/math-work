function auditRamseySampling(){
  function check(ok,name){if(!ok)throw Error(name);}
  function subsets(a,j){
    const result=[];
    function visit(lo,selected){
      if(selected.length===j){result.push(selected.slice());return;}
      for(let i=lo;i<=a.length-j+selected.length;i++){selected.push(a[i]);visit(i+1,selected);selected.pop();}
    }
    visit(0,[]);return result;
  }
  function choose(n,k){if(k<0||k>n)return 0n;let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v;}
  function pow2(n){return 1n<<BigInt(n);}
  function parity(x){let y=0;while(x){y^=1;x&=x-1;}return y;}
  function B(x,y,m){const mask=2**m-1;return parity(((x&mask)&(y>>>m))^((y&mask)&(x>>>m)));}
  function redExact(m,k){
    const a=Math.floor(k/2);if(a>m)return 0n;
    let count=1n;
    for(let i=0;i<a;i++){const h=2*(m-i);count*=((pow2(h)-1n)*pow2(h-1));}
    if(k%2)count*=pow2(2*m-2*a);
    return count;
  }
  function blueExact(m,k){
    let result=0n;
    for(let d=0;d<=Math.min(m,k);d++){
      let num=1n,den=1n,surj=1n;
      for(let i=0;i<d;i++){
        num*=pow2(2*m-i)-pow2(i);
        den*=pow2(d)-pow2(i);
        surj*=pow2(k)-pow2(i);
      }
      check(num%den===0n,'isotropic count');
      result+=(num/den)*surj;
    }
    return result;
  }
  function gramByExtension(m,k,bit){
    // State the rank of the sampled linear map, and the target Gram parity.
    // For zero Gram, adding a label in the old span gives 2^d choices.
    // For all-ones off diagonal, enumerate linear maps by kernel instead below.
    if(bit!==0)throw Error('blue extension expected');
    let vec=[1n];
    for(let i=0;i<k;i++){
      const out=Array(vec.length+1).fill(0n);
      for(let d=0;d<vec.length;d++)if(vec[d]){
        out[d]+=vec[d]*pow2(d);
        out[d+1]+=vec[d]*(pow2(2*m-d)-pow2(d));
      }
      vec=out;
    }
    return vec.reduce((a,b)=>a+b,0n);
  }
  const result={exhaustive_tuples:0,exhaustive_cells:[],exact_blue_dynamic_checks:0,red_probability_bounds:0,blue_probability_bounds:0,tensor_flat_checks:0,scalar_flat_checks:0,orthogonality_entries:0};
  for(const [m,k] of [[1,1],[1,2],[1,3],[1,4],[1,5],[1,6],[1,7],[1,8],[1,9],[2,1],[2,2],[2,3],[2,4],[3,1],[3,2],[3,3]]){
    let red=0,blue=0;const n=2**(2*m),v=[];
    function walk(isR,isB){
      if(v.length===k){red+=Number(isR);blue+=Number(isB);result.exhaustive_tuples++;return;}
      for(let x=0;x<n;x++){let r=isR,b=isB;for(const y of v){const z=B(x,y,m);if(z) b=false;else r=false;}v.push(x);walk(r,b);v.pop();}
    }
    walk(true,true);
    check(BigInt(red)===redExact(m,k)&&BigInt(blue)===blueExact(m,k),'direct enumeration');
    result.exhaustive_cells.push([m,k,red,blue]);
  }
  for(let m=1;m<=25;m++)for(let k=1;k<=47;k++){
    const K=k*(k-1)/2,total=pow2(2*m*k),red=redExact(m,k),blue=blueExact(m,k);
    check(blue===gramByExtension(m,k,0),'second blue count');
    result.exact_blue_dynamic_checks++;
    check(red*pow2(K)<=total,'red bound');result.red_probability_bounds++;
    const defect=Math.max(0,k-m);
    check(blue*pow2(K)<=8n*total*pow2(defect*(defect-1)/2),'blue bound 8');
    result.blue_probability_bounds++;
  }
  function rank(a,p){
    if(!a.length)return 0;
    const M=a.map(row=>row.map(x=>(x%p+p)%p));
    let d=0;
    for(let c=0;c<M[0].length&&d<M.length;c++){
      let i=d;while(i<M.length&&!M[i][c])i++;
      if(i===M.length)continue;[M[i],M[d]]=[M[d],M[i]];
      let inv=1;while((inv*M[d][c])%p!==1)inv++;
      for(let j=d+1;j<M.length;j++){const q=(M[j][c]*inv)%p;for(let l=c;l<M[j].length;l++)M[j][l]=(M[j][l]-q*M[d][l]+p*p)%p;}
      d++;
    }return d;
  }
  let seed=993783;function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
  for(let dim=2;dim<=5;dim++){
    const n=2**dim, ambient=Array.from({length:n},(_,i)=>i);
    for(let trial=0;trial<15;trial++){
      const perm=ambient.slice();for(let i=0;i<n-1;i++){const j=i+(rand()%(n-i));[perm[i],perm[j]]=[perm[j],perm[i]];}
      const t=2+trial%Math.min(8,n-1),X=perm.slice(0,t);
      const col=ambient.map(y=>X.map(x=>parity(x&y)?-1:1));
      for(let i=0;i<t;i++)for(let j=0;j<t;j++){
        const v=col.reduce((a,c)=>a+c[i]*c[j],0);check(v===(i===j?n:0),'Walsh orthogonality');result.orthogonality_entries++;
      }
      for(const p of [3,5,7,11])for(let f=0;f<5;f++){
        const selected=perm.slice(f,Math.min(n,f+f)),basis=selected.map(i=>col[i]),d=rank(basis,p);
        const occupied=col.filter(c=>rank([...basis,c],p)===d).length;
        check(t*occupied<=d*n,'orbit count');result.scalar_flat_checks++;
        for(let j=1;j<=Math.min(4,t);j++){
          const q=new Set(subsets(X,j).map(S=>S.reduce((a,b)=>a^b,0))).size;
          check(BigInt(q*occupied)<=BigInt(n)*choose(d+j-1,j),'tensor count');result.tensor_flat_checks++;
        }
      }
    }
  }
  return result;
}
console.log(JSON.stringify(auditRamseySampling(), null, 2));
