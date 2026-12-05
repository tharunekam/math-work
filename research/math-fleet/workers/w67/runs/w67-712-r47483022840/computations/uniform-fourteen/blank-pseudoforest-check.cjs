function check(n){
  const out=Array(n).fill(0),pairs=[],groups=[];
  const pairIndex=Array.from({length:n},()=>Array(n).fill(-1));
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){pairIndex[a][b]=pairIndex[b][a]=pairs.length;pairs.push([a,b]);groups.push([]);}
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++)
    groups[pairIndex[c][d]].push((1<<a)|(1<<b)|(1<<c)|(1<<d));
  let tested=0,valid=0,max=0,tight=0;const pop=x=>{let c=0;for(;x;x&=x-1)c++;return c;};
  function visit(i,m){
    if(i){for(const s of groups[i-1]){let fork=false;for(let a=0;a<n;a++)if((s>>a&1)&&pop(out[a]&s)>=2){fork=true;break;}if(!fork)return;}}
    if(i===pairs.length){
      tested++;valid++;if(m>n)throw Error("too many blank pairs");
      if(m>max){max=m;tight=0;}if(m===max)tight++;
      return;
    }
    const [a,b]=pairs[i];visit(i+1,m+1);out[a]|=1<<b;visit(i+1,m);out[a]^=1<<b;
    out[b]|=1<<a;visit(i+1,m);out[b]^=1<<a;
  }
  visit(0,0);return {n,labelledOrientations:3**pairs.length,admissible:valid,maxBlank:max,numberAtMaximum:tight};
}
const results=[1,2,3,4,5,6].map(check);
if(results[5].admissible!==2254608 || results[5].numberAtMaximum!==8880)throw Error('fork coverage census');
console.log(JSON.stringify(results));
