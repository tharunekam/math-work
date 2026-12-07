function certificate(){
 const k=6,n=64,full=(1n<<64n)-1n;
 function step(S,a){let next=0n;for(let s=0;s<n;s++)if((S>>BigInt(s))&1n){for(let e=0;e<2;e++){let z=(((s<<1)|a)^(s|((s>>1)|(e<<5))))&63;next|=1n<<BigInt(z)}}return next}
 const img=(S,w)=>{for(const a of w)S=step(S,+a);return S};
 function closure(S,a){let last;do{last=S;S|=step(S,a)}while(last!==S);return S}
 function unique(S,w){let text='';for(const a of w){let vals=new Set;for(let r=0;r<64;r++)if(S>>BigInt(r)&1n)vals.add(r&1);
   text+=a==='1'?'x':vals.size===1?[...vals][0]:'?';S=step(S,+a)}return text}
 const hx=x=>'0x'+x.toString(16);
 function strip(S){const Ap=step(S,0),Bp=img(S,'1111'),ABig=closure(img(Ap,'111111111'),1),BBig=closure(img(Bp,'000000000'),0);
  const A7=img(Ap,'1111111'),B7=img(img(Bp,'0000000'),'10'),B9=img(BBig,'10');
  return {next:A7|ABig|B7|B9,Ap,Bp,ABig,BBig,A7,B7,B9,Aprofile:unique(S,'0'),Bprofile:unique(Bp,'000000000'),B7suffix:unique(img(Bp,'0000000'),'10'),B9suffix:unique(BBig,'10'),Bextra:unique(BBig,'0')};
 }
 let values=[],S=full;
 for(let stage=0;;stage++){let h=strip(S);values.push({input:hx(S),...Object.fromEntries(Object.entries(h).map(([k,v])=>[k,typeof v==='bigint'?hx(v):v]))});if(h.next===S)break;S=h.next;}
 return values;
}
function independent(certs) {
  const trans=(s,a,e)=>{const bit=j=>j===0?a:j===7?e:(s>>(j-1))&1;let out=0;for(let j=1;j<=6;j++)out|=(bit(j-1)^(bit(j)|bit(j+1)))<<(j-1);return out};
  const table=[0,1].map(a=>Array.from({length:64},(_,s)=>[trans(s,a,0),trans(s,a,1)]));
  const states=mask=>Array.from({length:64},(_,s)=>s).filter(s=>BigInt(mask)>>BigInt(s)&1n);
  const step=(S,a)=>[...new Set(S.flatMap(s=>table[a][s]))];
  const sub=(S,D)=>S.every(s=>D.includes(s));
  const scan=(S,w,read=false)=>{let profile='';for(let a of w){const bits=new Set(S.map(s=>s&1));profile+=a==='1'?'x':bits.size===1?[...bits][0]:'?';S=step(S,+a)}return {S,profile}};
  let checks=0;
  for(let j=0;j<3;j++){let s=certs[j],I=states(s.input),D=states(s.next),A=states(s.ABig),B=states(s.BBig),Ap=scan(I,'0').S,Bp=scan(I,'1111').S;
    for(let ok of [sub(scan(I,'01111111').S,D),sub(scan(Ap,'111111111').S,A),sub(step(A,1),A),sub(A,D),sub(scan(I,'1111000000010').S,D),sub(scan(Bp,'000000000').S,B),sub(step(B,0),B),sub(scan(B,'10').S,D)]){if(!ok)throw Error('closure '+j);checks++}
    if(j===2&&(!B.every(s=>s&1)||scan(I,'0').profile!=='0'||scan(Bp,'000000000').profile!=='011111111'||scan(B,'10').profile!=='x0'))throw Error('masked output')
  }
  const tiles=[7,9,10,14].flatMap(q=>[['0'+'1'.repeat(q),'0'+'x'.repeat(q)],['1111'+'0'.repeat(q)+'10','xxxx0'+'1'.repeat(q-1)+'x0']]);
  let words=0,postWarmupTicks=0;const stable=states(certs[2].input);
  function visit(S,j){if(j===4){words++;return}for(const [w,prof] of tiles){const d=scan(S,w);if(j>=2){if(d.profile!==prof||!sub(d.S,stable))throw Error('mixture profile');postWarmupTicks+=w.length}visit(d.S,j+1)}}
  visit(states(certs[0].input),0);
  return {stage_sizes:certs.map(x=>states(x.input).length),finite_envelope_checks:checks,independent_local_transitions:256,four_block_parameter_mixtures:words,white_and_masked_ticks_after_two_blocks:postWarmupTicks};
}
function eightWitness(w,basin){const M=2**(6+w.length)-1;for(let s=0;s<64;s++)if(basin>>BigInt(s)&1n)for(let e=0;e<2**w.length;e++){const start=s+64*e;let a=start,external='';for(const c of w){external+=(a>>6)&1;a=(((a<<1)|(+c))^(a|(a>>>1)))&M}const end=a&63;if(!(basin>>BigInt(end)&1n))return {driver:w,initial_six_strip:s,initial_eastern_half_integer:start,outer_site_over_time:external,final_six_strip:end}}throw Error('no escaped physical strip');}
const masks=certificate(); console.log(JSON.stringify({masks,independent:independent(masks),excluded_parameter_witnesses:["0"+"1".repeat(8),"1111"+"0".repeat(8)+"10"].map(w=>eightWitness(w,BigInt(masks[2].input)))},null,2));
