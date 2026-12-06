function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }

function lambdaSearch(Lmax,hDigits,cDigits,jmax){
 const capH=10n**BigInt(hDigits),capC=10n**BigInt(cDigits),stats={lambdas:0,heights:0,positions:0,integerPairs:0,regular:0,distinct:0,plus:0,minus:0,exactRoots:0},models=new Map,hits=[];
 for(let l=2;l<=Lmax;l++){stats.lambdas++;const L=BigInt(l),mu=L*L-1n;
 for(let k=1,old=0n,h=1n;h<=capH;k++,[old,h]=[h,2n*L*h-old]){stats.heights++;
   const B=mu*h,N=2n*h+1n,z=k===1?L:L*h-old;
   if(z*z!==1n+B*h)throw Error('height');
   function at(j,p,q) {
     const S=(p+q)/2n,C=S*S-mu;if(C>capC)return false;stats.positions++;
     if((h+1n)*p*p%mu||(h+1n)*q*q%mu)return true;stats.integerPairs++;
     const X=(h+1n)*p*p/mu-1n,Y=(h+1n)*q*q/mu-1n,v=(h+1n)*p*q;
     if(v%mu)return true;const w=v/mu-N;if(w<=0n||w%h||C<=B||X<=0n||Y<=0n)return true;stats.regular++;
     const R=w/h,marks=[X,Y,h,R];if(new Set(marks.map(String)).size!==4)return true;
     if(C!==1n+B+B*R)throw Error('regular identity');
     const key=B+','+C;let item=models.get(key);if(!item){if(!marks.every(x=>square((1n+x)*(1n+B*x)*(1n+C*x))))throw Error('positive mark');item={abc:['1',String(B),String(C)],src:[l,k,String(h),j],marks:new Set};models.set(key,item);}
     for(const x of marks)item.marks.add(String(x));
     for(const m of [L+1n,L-1n]){const sign=m===L+1n?1n:-1n,up=S-m-sign;if(up<=0n||up%(2n*m))continue;
       if(sign===1n)stats.plus++;else stats.minus++;const x=up/(2n*m);
       if(1n+C*x!==(1n+x)*(S-m)**2n)throw Error('moving identity');
       if(square(1n+B*x)){stats.exactRoots++;const already=item.marks.has(String(x));item.marks.add(String(x));hits.push([l,k,String(h),j,Number(sign),String(x),already]);}
     }return true;
   }
   let p=L-1n,q=(4n*h+1n)*(L-1n)-2n;
   for(let j=0;j<=jmax&&at(j,p,q);j++)[p,q]=[q,2n*N*q-p];
   p=L+1n;q=L-1n;for(let j=-1;j>=-jmax&&at(j,p,q);j--)[p,q]=[2n*N*p-q,p];
 }}
 const out=[...models.values()].map(r=>({...r,marks:[...r.marks]}));stats.distinct=out.length;
 return{Lmax,hDigits,cDigits,jmax,stats,hits,models:out};
}
const r=lambdaSearch(200,100,1200,500);
console.log(JSON.stringify({params:[r.Lmax,r.hDigits,r.cDigits,r.jmax],stats:r.stats,hits:r.hits},null,2));
