"use strict";
function replay(){
  const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
  const pop=x=>{let n=0;while(x){x&=x-1n;n++}return n};
  const bit=i=>1n<<BigInt(i);
  function cube(n){
    const V=1<<n, edges=[], ix=new Map(), faces=[];
    for(let i=0;i<n;i++)for(let x=0;x<V;x++)if(!(x&(1<<i))){ix.set(i*V+x,edges.length);edges.push([x,x^(1<<i),i])}
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<V;x++)if(!(x&((1<<i)|(1<<j)))){
      const y=x^(1<<i),z=x^(1<<j);
      const e=[ix.get(i*V+x),ix.get(j*V+x),ix.get(i*V+z),ix.get(j*V+y)];
      faces.push({axes:(1<<i)|(1<<j),e,mask:e.reduce((a,b)=>a|bit(b),0n)})
    }
    return {n,V,edges,faces,all:bit(edges.length)-1n}
  }
  const free=(c,h)=>c.faces.every(f=>(h&f.mask)!==f.mask);
  function gauge(c,g){let a=0n;for(let e=0;e<c.edges.length;e++){const [x,y]=c.edges[e];if(((g>>BigInt(x))^(g>>BigInt(y)))&1n)a|=bit(e)}return a}
  let stats={schema:1,local_probability_checks:0,local_deletion_outcomes:0,local_monochrome_patterns:0,graphs:0,subset_incidence_checks:0,read_multiplicity_checks:0,expected_checks:0,literal_deletion_gauge_pairs:0,row_surgery_checks:0};
  const c2=cube(2),face=c2.faces[0];
  for(let absent=0;absent<4;absent++){
    const h=c2.all^bit(absent);
    for(let g=0n;g<16n;g++){
      const sw=gauge(c2,g);
      let patterns=[];
      for(let b=h;;b=(b-1n)&h){
        let t=b^sw;
        stats.local_deletion_outcomes++;
        if(t===0n||t===c2.all)patterns.push(b);
        if(b===0n)break
      }
      assert(patterns.length===1,"unique monochrome deletion pattern");
      stats.local_monochrome_patterns+=patterns.length;
      for(let d=2;d<=12;d++)for(let q=1;q*2<=d;q++){
        const kept=pop(patterns[0]);
        let w=q**(3-kept)*(d-q)**kept;
        assert(w>=q**3,"local lower bound");
        stats.local_probability_checks++
      }
    }
  }
  let seed=918273645;
  const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
  const randomMask=c=>{let a=0n;for(let i=0;i<c.edges.length;i++)if(rnd()&0x80000000)a|=bit(i);return a};
  const c3=cube(3),c4=cube(4), samples=[];
  function controls(c,h){
    assert(free(c,h),"input free");
    stats.graphs++;
    for(let s=0;s<1<<c.n;s++){
      const m=pop(BigInt(s));if(m<2)continue;
      const fs=c.faces.filter(f=>(f.axes&s)===f.axes);
      let es=0,t=0,total=0,read=Array(c.edges.length).fill(0);
      for(let i=0;i<c.edges.length;i++)if((s&(1<<c.edges[i][2]))&&(h&bit(i)))es++;
      for(const f of fs){
        let k=pop(h&f.mask);total+=k;
        if(k===3){t++;for(const i of f.e)if(h&bit(i))read[i]++}
      }
      assert(fs.length===m*(m-1)*c.V/8,"face number");
      assert(total===es*(m-1),"edge-face incidence");
      assert(t>=total-2*fs.length,"three-face lower bound");
      stats.subset_incidence_checks++;
      for(let i=0;i<read.length;i++){assert(read[i]<=m-1,"read multiplicity");stats.read_multiplicity_checks++}
    }
  }
  for(let h=0n;h<=c2.all;h++)if(free(c2,h))controls(c2,h);
  for(let h=0n;h<=c3.all;h++)if(free(c3,h)){
    controls(c3,h);if(pop(h)===9||rnd()%47===0)samples.push(h);
  }
  for(const h of samples){
    const den=3**pop(h),subs=[];
    for(let b=h;;b=(b-1n)&h){subs.push([b,2**pop(b)]);if(b===0n)break}
    assert(subs.reduce((a,b)=>a+b[1],0)===den,"probability normalization");
    for(let g=0n;g<128n;g++){
      const sw=gauge(c3,g),acc=Array(c3.faces.length).fill(0);
      for(const [b,w] of subs){
        const a=b^sw;
        for(let j=0;j<c3.faces.length;j++){let f=c3.faces[j],t=a&f.mask;if(t===0n||t===f.mask)acc[j]+=w}
        stats.literal_deletion_gauge_pairs++
      }
      for(let s=0;s<8;s++){
        if(pop(BigInt(s))<2)continue;
        let t=0,num=0;
        for(let j=0;j<c3.faces.length;j++){let f=c3.faces[j];if((f.axes&s)===f.axes&&pop(h&f.mask)===3){t++;num+=acc[j]}}
        assert(27*num>=den*t,"exact global mean lower bound");
        stats.expected_checks++;
      }
    }
  }
  for(let a=0;a<160;a++){
    let h=randomMask(c4);
    for(const f of c4.faces)if((h&f.mask)===f.mask)h^=bit(f.e[rnd()%4]);
    controls(c4,h);
    for(let t=0;t<32;t++){
      let s=3+(rnd()%13);if(pop(BigInt(s))<2)continue;
      const b=h&randomMask(c4),sw=gauge(c4,BigInt(rnd()&65535)),z=b^sw;
      let outside=0n;for(let e=0;e<c4.edges.length;e++)if(!(s&(1<<c4.edges[e][2])))outside|=bit(e);
      const out=z^(randomMask(c4)&outside);
      for(const f of c4.faces)if((f.axes&s)===f.axes){
        assert((out&f.mask)===(z&f.mask),"unchanged retained rows");
        stats.row_surgery_checks++
      }
    }
  }
  return stats
}
console.log(JSON.stringify(replay()));
