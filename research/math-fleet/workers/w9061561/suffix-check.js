"use strict";
function checkWidth(w) {
  const q=10**w, m=10*q, seen=new Uint8Array(q);
  for(let i=0,tri=0;i<2*m;++i) {
    let s=tri, prev=s%10, e=0, place=1;
    for(let j=0;j<w;++j) {s=Math.floor(s/10); const d=s%10;e+=place*Math.abs(d-prev);place*=10;prev=d;}
    seen[e]=1;tri=(tri+i+1)%m;
  }
  let masks=new Uint16Array([1023]);
  for(let j=0;j<w;++j) {
    const next=new Uint16Array(10*masks.length);
    for(let i=0;i<masks.length;++i) for(let digit=0;digit<10;++digit)
      next[10*i+digit]=((masks[i]<<digit)|(masks[i]>>digit))&1023;
    masks=next;
  }
  let physical=0,accepted=0,triangout=0,badTri=[];
  const valid=(1<<0)|(1<<1)|(1<<5)|(1<<6);
  const out=new Uint8Array(q);
  for(let j=0,t=0;j<2*q;++j){out[t]=1;t=(t+j+1)%q;}
  for(let i=0;i<q;++i) {
    physical+=Number(masks[i]!==0);const truth=!!(masks[i]&valid);
    if(truth!==!!seen[i])throw Error("suffix mismatch at "+w+"/"+i);
    if(truth)accepted++;
    if(out[i] && masks[i]){triangout++; if(!truth)badTri.push(i);}
  }
  return {width:w,input_index_classes:2*m,all_output_words:q,physical,positive_triangular_suffix:accepted,physical_but_impossible:physical-accepted,physically_possible_triangular_residues:triangout,impossible_among_physically_possible_triangular_residues:badTri.length,...(w===3?{exceptional_three_digit_residues:badTri}:{})};
}
function transform(n){
  const s=String(n);
  return BigInt(Array.from(s.slice(1),(v,i)=>String(Math.abs(Number(v)-Number(s[i])))).join("")||"0");
}
function solveSuffix(word) {
  if(!/^[0-9]+$/.test(word))throw Error("nondecimal word");
  let states=new Set(Array.from({length:10},(_,i)=>i)),hist=[];
  for(const t of word){
    const p=new Map();for(const x of states)for(let y=0;y<10;y++)if(Math.abs(y-x)===Number(t))p.set(y,x);
    hist.push(p);states=new Set(p.keys());
  }
  let d=[0,1,5,6].find(x=>states.has(x)); if(d===undefined)return null;
  const digits=[d];for(let i=hist.length-1;i>=0;i--){d=hist[i].get(d);digits.push(d);}
  const input=digits.reverse().join(""),a=BigInt(input);
  let b=BigInt(({0:0,1:3,5:5,6:4})[digits[digits.length-1]]), m=10n;
  for(let k=0;k<word.length;k++){
    let roots=[];
    for(let j=0n;j<10n;j++){const c=b+j*m;if((2n*c*c+c-a)%(10n*m)===0n)roots.push(c);}
    if(roots.length!==1)throw Error("singular lift");b=roots[0];m*=10n;
  }
  const n=2n*(b+m), x=n*(n+1n)/2n,y=transform(x);
  if(x%m!==a || y%(10n**BigInt(word.length))!==BigInt(word))throw Error("actual decimal suffix mismatch");
  return {word,input_suffix:input,index:String(n),index_step:String(2n*m),triangle:String(x),actual_adjacent_difference:String(y),even_half_residue:String(b)};
}
function integerSqrt(n){if(n<0n)throw Error("negative");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const t=(x+n/x)/2n;if(t>=x)return x;x=t}}
function prefixWord(e){
  const tr=[];let a=new Set(Array.from({length:9},(_,i)=>i+1));for(const t of e){const b=new Map();for(const x of a)for(let y=0;y<10;y++)if(Math.abs(x-y)===Number(t))b.set(y,x);tr.push(b);a=new Set(b.keys())}if(!a.size)return null;let z=[...a][0],digits=[z];for(let i=tr.length-1;i>=0;i--){z=tr[i].get(z);digits.push(z)}return digits.reverse().join("");
}
function ends(prefix,suffix,shift) {
  const pword=prefixWord(prefix),s=solveSuffix(suffix);if(pword===null||s===null)return null;
  const p=BigInt(pword),b=BigInt(s.even_half_residue),m=BigInt(s.index_step)/2n;
  const L=p*10n**BigInt(shift),U=(p+1n)*10n**BigInt(shift);
  let lo=(integerSqrt(8n*L+1n)-1n)/2n;if(lo*(lo+1n)/2n<L)lo++;
  const per=2n*m,n=lo+((2n*b-lo)%per+per)%per;const X=n*(n+1n)/2n;
  if(X>=U)throw Error("the chosen gap bound did not suffice");
  const out=transform(X),raw=Array.from(String(X).slice(1),(v,i)=>String(Math.abs(Number(v)-Number(String(X)[i])))).join("");
  if(!raw.startsWith(prefix)||!raw.endsWith(suffix))throw Error("digital end check");
  return {prefix,suffix,shift,prefix_of_input:pword,input_index:String(n),actual_triangle:String(X),raw_difference:raw,canonical_difference:String(out)};
}
function main(){
 return {checks:[1,2,3,4,5,6].map(checkWidth),explicit_suffix_witnesses:["0","171","0066","222111","99","916","090909","123432112345"].map(w=>({word:w,certificate:solveSuffix(w)})),two_sided_triangular_witnesses:[["222111","222111",22],["31415","12345",20],["99","99",13],["0066","0066",17],["22222221111111","22222221111111",52]].map(z=>ends(...z))};
}
if (typeof module!=="undefined" && require.main===module)console.log(JSON.stringify(main(),null,2));
