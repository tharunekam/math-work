// Independent audit of both finite components of W50's characteristic seven lemma.
// Uses normalization on ordered domain pairs and a determinant for slope equality.
function plus(x){return ((x%7)+7)%7}
function divide(a,b){for(let t=0;t<7;t++)if(plus(b*t-a)===0)return t;throw new Error("division by zero")}
function perms(a){if(!a.length)return [[]];return a.flatMap(x=>perms(a.filter(y=>x!==y)).map(v=>[x,...v]))}
function representatives(){const by=new Map();for(const tail of perms([2,3,4,5,6])){
 const pi=[0,1,...tail];let key=null;
 for(let a=0;a<7;a++)for(let b=0;b<7;b++)if(a!==b){
   const s=Array.from({length:7},(_,j)=>divide(pi[plus(a+j*(b-a))]-pi[a],pi[b]-pi[a])).join('');
   if(key===null||s<key)key=s;
 }
 by.set(key,(by.get(key)??0)+1);
 }return [...by.entries()].sort()
}
function minCross(s,t){
 if(!s||!t)return 0;
 let best=100;
 for(let a=0;a<=Math.floor(s/2);a++)for(let b=0;b<=Math.floor(t/2);b++){
  const diff=Math.min(7,s-a+t-b-1);
  best=Math.min(best,diff+(a*b?Math.min(7,a+b-1):0));
 }return best
}
function run(){
 const orbits=representatives(), floors=Array.from({length:5},(_,s)=>Array.from({length:5},(_,t)=>minCross(s,t)));
 const receipt={normalized_permutations:120,full_permutations:5040,orbits,surplus_profiles:0,high6:0,total_profiles:0,
  remaining:[],rejected_by_nonparallel:0,rejected_by_line:0,unresolved:0};
 for(const [key] of orbits){
  const pi=[...key].map(Number),products=Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>plus((j-i)*(pi[j]-pi[i]))));
  const sizes=Array(7).fill(0);
  for(let iter=0;iter<78125;iter++){
   receipt.total_profiles++;
   const n=sizes.reduce((a,b)=>a+b,0),cross=(n*n-sizes.reduce((a,b)=>a+b*b,0))/2;
   if(cross>n){
    receipt.surplus_profiles++;const B=Math.ceil(cross/n)-1;if(B>=6)receipt.high6++;
    const bound=Array(7).fill(0);
    for(let i=0;i<7;i++)for(let j=0;j<i;j++){const h=products[i][j];bound[h]=Math.max(bound[h],floors[sizes[i]][sizes[j]])}
    const lower=bound.reduce((a,b)=>a+b,0);
    if(lower<=B){
     if(lower!==B)throw Error("budget slack");
     let nonparallel=false,tooMany=false;
     for(let i=0;i<7;i++)if(sizes[i]>=2){
      const forced=[];for(let j=0;j<7;j++)if(j!==i&&sizes[j]&&bound[products[i][j]]===1)forced.push(j);
      for(const j of forced)for(const t of forced)
        if(plus((j-i)*(pi[t]-pi[i])-(t-i)*(pi[j]-pi[i]))!==0)nonparallel=true;
      if(forced.length>=B+2)tooMany=true;
     }
     const reason=nonparallel?"nonparallel":tooMany?"line":"unresolved";
     receipt.remaining.push([key,iter,B,reason]);if(nonparallel)receipt.rejected_by_nonparallel++;
     else if(tooMany)receipt.rejected_by_line++;else receipt.unresolved++;
    }
   }
   for(let k=0;k<7;k++){if(++sizes[k]<5)break;sizes[k]=0}
  }
 }
 return receipt
}
console.log(JSON.stringify(run(),null,2));
