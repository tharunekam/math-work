/** Reproduce the right-half decision tree accepted by PhysicalMaskedDecision.check. */
export function rightCertificates(){
  const bits=Array.from({length:45},(_,i)=>1n<<BigInt(i)),powers=bits.map(Number),full=(1n<<45n)-1n;
  const capacity=new Uint8Array(1<<20),pop=new Uint8Array(1<<20);
  for(let w=1;w<capacity.length;w++){
    pop[w]=pop[w&(w-1)]+1;
    let d=1,z=0;
    for(;3*d<20;d++){z=w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d));if(z)break;}
    if(!z){capacity[w]=pop[w];continue;}
    const a=z&-z;
    capacity[w]=Math.max(capacity[w^a],capacity[w^(a<<d)],capacity[w^(a<<(2*d))],capacity[w^(a<<(3*d))]);
  }
  const graph=[];
  for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++){
    let l=0n,r=0n;for(let j=0;j<4;j++){const k=a+j*d;if(k<45)l|=bits[k];else r|=bits[k-45];}
    if(r)graph.push([l,r]);
  }
  const masks=Array.from({length:21},(_,n)=>2**n-1);
  const pc=x=>{let n=0;for(;x;x&=x-1n)n++;return n;};
  return function build(fixed,target=18){
    const l=BigInt(fixed),clauses=graph.filter(([v])=>(v&l)===v).map(e=>e[1]);
    function allow(on,off){
      let banned=off;
      for(const c of clauses){const holes=c&~on;if(!holes)banned|=c;else if(!(holes&(holes-1n)))banned|=holes;}
      return full&~banned;
    }
    function budget(domain){
      const w=Number(domain),best=new Uint8Array(46),choice=new Uint8Array(46);
      for(let i=44;i>=0;i--){
        const suffix=Math.floor(w/powers[i]);let value=100,size=0;
        for(let n=1;n<=Math.min(20,45-i);n++){
          const proposal=capacity[suffix&masks[n]]+best[i+n];
          if(proposal<=value){value=proposal;size=n;}
        }
        best[i]=value;choice[i]=size;
      }
      return {score:best[0],choice};
    }
    let nodes=0,leaves=0;
    function search(on,off){
      nodes++;
      const domain=allow(on,off),b=budget(domain);
      if(b.score<=target){
        const widths=[];for(let i=0;i<45;i+=b.choice[i])widths.push(b.choice[i]);
        leaves++;return widths;
      }
      let pivot=-1,key=1e9;
      for(let i=0;i<45;i++)if((domain&bits[i])&&!(on&bits[i])){
        const selected=allow(on|bits[i],off),omitted=domain^bits[i];
        const hi=budget(selected).score,lo=budget(omitted).score;
        const score=1e5*Math.max(hi,lo)+1000*(hi+lo)+10*pc(selected)+i/90;
        if(score<key){key=score;pivot=i;}
      }
      if(pivot<0)throw Error('right-side counterexample');
      return {site:45+pivot,no:search(on,off|bits[pivot]),yes:search(on|bits[pivot],off)};
    }
    const tree=search(0n,0n);return {fixed:String(fixed),target,nodes,leaves,tree};
  };
}