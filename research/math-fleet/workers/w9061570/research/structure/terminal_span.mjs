function prefilter({maxPrime,maxRank,single}) {
  const primes=[];for(let n=2;n<=maxPrime;n++)if(!primes.some(p=>p*p<=n&&n%p===0))primes.push(n);
  const D=n=>10**String(n).length,rows=[];
  for(let r=5;r<=maxRank;r++) for(const q of primes) {
    const available=primes.filter(p=>p<q);
    if(available.length<r-1)continue;
    for(let b=single?r-1:r;b<=(single?r-1:8*r-1);b++) {
      const allow=available.filter(p=>(p!==2||b%2===0)&&(p!==5||b%5===0));
      for(const p of allow){
        if(b%2===0&&p!==2)break;
        if(b%5===0&&p>5)break;
        let aft=allow.filter(z=>z>p),forced=[];
        if(b%5===0&&p!==5){forced=[5];aft=aft.filter(z=>z!==5);}
        const need=r-2-forced.length;if(need<0||aft.length<need)continue;
        aft.sort((x,y)=>D(y)*x-D(x)*y);
        let num=BigInt(10*p+2),den=BigInt(p);
        for(const z of [...forced,...aft.slice(0,need)]){num*=BigInt(10*D(z));den*=BigInt(z);}
        let Q=BigInt(q)**BigInt(b)*den,max=num*BigInt(D(q)*D(b));
        if(Q<max)rows.push({r,q,b,p,slack:Number(1000n*max/Q)/1000});
      }
    }
  }
  return rows;
}
export function testSpan(rows,maxPrime=272) {
  const D=n=>10n**BigInt(String(n).length),primes=[];
  for(let n=2;n<=maxPrime;n++)if(!primes.some(p=>p*p<=n&&n%p===0))primes.push(n);
  const out={feasible_starts:rows.length,first_powers:0,nodes:0,complete_codes:0,fixed:[],by_arity:{}};
  for(const row of rows){
    const {p,q,r,b}=row, slack=BigInt(Math.floor(row.slack)+1);
    const end=BigInt(q)**BigInt(b), tailW=D(q)*D(b),tail=BigInt(String(q)+b),P=BigInt(p);
    const aft=primes.filter(x=>x>p&&x<q&&(x!==5||b%5===0));
    const k0=r-2;
    const tops=Array.from({length:aft.length+1},(_,i)=>{
      const list=aft.slice(i).sort((a,c)=>Number(D(c)*BigInt(a)-D(a)*BigInt(c)));
      const t=[[1n,1n]];let n=1n,d=1n;
      for(const z of list){n*=10n*D(z);d*=BigInt(z);t.push([n,d]);}
      return t;
    });
    const options=aft.map(z=>{const ray=[];for(let e=1;e<=8*r-1;e++){
      const zp=BigInt(z)**BigInt(e);
      if(10n*zp>=slack*D(e)*BigInt(z))continue;
      ray.push([zp,D(z)*D(e),BigInt(String(z)+e)]);
    }return ray;});
    const paths=[];
    function visit(i,k,F,C,has5){
      if(k>aft.length-i)return;
      const [n,d]=tops[i][k];
      if((C+1n)*n*tailW<=F*d*end)return;
      out.nodes++;
      if(!k){
        if(b%5===0&&!has5)return;
        out.complete_codes++;
        if(F*end===C*tailW+tail)out.fixed.push([p,q,r,b,...paths,String(F*end)]);
        return;
      }
      for(let j=i;j+k<=aft.length;j++){
        if(b%5===0&&!has5&&aft[j]>5)break;
        for(const [power,width,block]of options[j]){
          paths.push(String(block));visit(j+1,k-1,F*power,C*width+block,has5||aft[j]===5);paths.pop();
        }
      }
    }
    for(let a=1;a<=8*r-1;a++){
      const first=P**BigInt(a),C=BigInt(String(p)+a);
      if((10n*P+2n)*first>=slack*P*(C+1n))continue;
      out.first_powers++;visit(0,k0,first,C,p===5);
    }
    out.by_arity[r]=(out.by_arity[r]||0)+1;
  }
  return out;
}

export function reverseSpan({maxPrime,maxRank,single}) {
  const primes=[];for(let n=2;n<=maxPrime;n++){let ok=true;
    for(let j=2;j*j<=n;j++)if(n%j===0){ok=false;break;}if(ok)primes.push(n);}
  const D=n=>10n**BigInt(String(n).length);
  const result={outer_cases:0,backward_nodes:0,fully_compared:0,fixed:[]};
  for(let r=5;r<=maxRank;r++)for(const q of primes){
    const earlier=primes.filter(x=>x<q);
    if(earlier.length+1<r)continue;
    for(let b=single?r-1:r;b<=(single?r-1:8*r-1);b++){
      const odd=b%2===1,need5=b%5===0,allowed=earlier.filter(x=>(x!==2||!odd)&&(x!==5||need5));
      if(allowed.length<r-1)continue;
      const pow=BigInt(q)**BigInt(b),w=D(q)*D(b),tail=BigInt(String(q)+b);
      const upper=(xs,k)=>{
        const top=[...xs].sort((a,c)=>Number(D(c)*BigInt(a)-D(a)*BigInt(c))).slice(0,k);
        let n=11n,d=1n;for(const x of top){n*=10n*D(x);d*=BigInt(x);}
        return [n,d];};
      const top=upper(allowed,r-2);
      if(top[0]*w<=top[1]*pow)continue;
      const ceiling=(top[0]*w)/(top[1]*pow)+1n;
      result.outer_cases++;
      const gains=allowed.map((z,i)=>Array.from({length:r},(_,k)=>upper(allowed.slice(0,i+1),k)));
      const opts=allowed.map(z=>{const arr=[];
        for(let e=1;e<8*r;e++){const n=BigInt(z)**BigInt(e);
          if(10n*n<ceiling*BigInt(z)*D(e))arr.push([n,D(z)*D(e),BigInt(String(z)+e)]);}
        return arr;});
      function walk(i,remaining,F,W,T,found5){
        if(i+1<remaining)return;
        const [n,d]=gains[i][remaining-1];
        if(n*W<=d*F)return;
        result.backward_nodes++;
        if(remaining===1){
          for(let m=0;m<=i;m++){
            const p=allowed[m],P=BigInt(p);
            if(!odd&&p!==2)break;
            if(need5&&!found5&&p!==5)continue;
            for(let a=1;a<8*r;a++){
              const first=P**BigInt(a),block=BigInt(String(p)+a);
              if(first*F>=(block+1n)*W)continue;
              result.fully_compared++;
              if(first*F===block*W+T)result.fixed.push([p,a,q,b,r,String(first*F)]);
            }
          }
          return;
        }
        for(let j=remaining-1;j<=i;j++){
          const p=allowed[j];
          for(const [P,V,c]of opts[j])walk(j-1,remaining-1,F*P,W*V,c*W+T,found5||p===5);
        }
      }
      walk(allowed.length-1,r-1,pow,w,tail,false);
    }
  }
  return result;
}

const single=process.argv.includes("--gap-two");
const scope=single ? {maxPrime:1640,maxRank:39,single:true} : {maxPrime:272,maxRank:30,single:false};
const rows=prefilter(scope),front=testSpan(rows,scope.maxPrime),back=reverseSpan(scope);
if(127n**30n<341n*100n**30n || 273n**4n<55n*100n**4n ||
    173n**38n<429n*100n**39n || 1641n**3n<44n*100n**4n)
  throw Error("invalid inductive boundary");
const reference=single?[1876,20176149,28320832,20766001]:[323,52893,84294,54205];
if(front.feasible_starts!==reference[0]||front.complete_codes!==reference[1]||front.fixed.length||
   back.backward_nodes!==reference[2]||back.fully_compared!==reference[3]||back.fixed.length)
  throw Error("search replay differs from archived counts");
console.log(JSON.stringify({scope,front,back},null,2));
