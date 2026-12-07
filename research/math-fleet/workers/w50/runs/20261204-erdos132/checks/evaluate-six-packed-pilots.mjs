function exactPilotEvaluation(row, weights) {
  const input=JSON.parse(row.literal.replace(/\b(word|scale|factors|terms)\s*:=/g,'"$1":').replace(/\(/g,"[").replace(/\)/g,"]").replace(/-?\d+/g,'"$&"'));
  const n=row.n, word=BigInt(input.word), primes=[2,3,5,7,11,13,17,19];
  const abs=x=>x<0n?-x:x;
  const constant=x=>({value:x,mass:abs(x),degree:0,width:0});
  const plus=(a,b,sign)=>({value:a.value+sign*b.value,mass:a.mass+b.mass,degree:Math.max(a.degree,b.degree),width:Math.max(a.width,b.width)});
  const add=(a,b)=>plus(a,b,1n), sub=(a,b)=>plus(a,b,-1n);
  const mul=(a,b)=>({value:a.value*b.value,mass:a.mass*b.mass,degree:a.degree+b.degree,width:Math.max(a.width,b.width)});
  const zero=constant(0n), one=constant(1n);
  const occurrence=new Set();
  for(let i=0;i<n*(n-1)/2;i++) occurrence.add(Number((word>>BigInt(3*i))%8n));
  if(occurrence.size!==6||[...occurrence].some(x=>x<0||x>=6))throw Error("unobserved physical hue");
  if(BigInt(input.scale)===0n||input.factors.some(([a,b])=>+a>=6||(+b&&(+b-1>=6||+a===+b-1))))throw Error("invalid factor");
  function run(values){
    function variable(index){return index===0?one:{value:values[index-1],mass:1n,degree:1,width:index}}
    const left=input.factors.reduce((acc,[a,b])=>mul(acc,+b===0?variable(+a):sub(variable(+a),variable(+b-1))),constant(BigInt(input.scale)));
    function edge(i,j){
      if(i===j)return zero;
      const a=Math.min(i,j), b=Math.max(i,j), h=a*(2*n-a-1)/2+b-a-1;
      return variable(Number((word>>BigInt(3*h))%8n)%6);
    }
    function minor(code){
      const vertices=Array.from({length:7},(_,k)=>Number((BigInt(code)>>BigInt(4*k))%16n)%n);
      const matrix=vertices.slice(1,4).map(i=>vertices.slice(4).map(j=>sub(add(edge(vertices[0],i),edge(vertices[0],j)),edge(i,j))));
      const [a,b,c]=matrix;
      return add(sub(mul(a[0],sub(mul(b[1],c[2]),mul(b[2],c[1]))),mul(a[1],sub(mul(b[0],c[2]),mul(b[2],c[0])))),mul(a[2],sub(mul(b[0],c[1]),mul(b[1],c[0]))));
    }
    function multiplier(polynomial){
      return polynomial.reduce((acc,[encoded,coefficient])=>{
        let z=Number(encoded), monomial=constant(BigInt(coefficient));
        if(!z) throw Error("malformed prime code");
        for(const [i,prime] of primes.entries()){while(z%prime===0){z/=prime;monomial=mul(monomial,variable(i));}}
        if(z!==1)throw Error("invalid prime code");
        return add(acc,monomial);
      },zero);
    }
    const right=input.terms.reduce((acc,[code,terms])=>add(acc,mul(multiplier(terms),minor(code))),zero);return sub(left,right);
  }
  const almost=run(Array(5).fill(1n));const d=Math.max(3,almost.degree);if(d>5||almost.width>5)throw Error("outside tested proof");
  const radix=almost.mass+1n,slots=weights[d].slice(1).map(w=>radix**BigInt(w));
  const tested=run(slots);if(tested.value!==0n) throw Error("false exact Lean evaluation on "+row.row);
  return {case:row.row,sites:n,degree:almost.degree,width:almost.width,majorant:almost.mass.toString(),radix:radix.toString(),largest_slot_bits:slots.at(-1).toString(2).length,observed_hues:occurrence.size,residual:"0"};
}

import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
const data = join(dirname(fileURLToPath(import.meta.url)), '../certificates/six-colour-packing');
const weights=Object.fromEntries(JSON.parse(readFileSync(join(data,'weights.json'),'utf8')).map(row=>[row.degree,row.weights]));
const rows=[];
for(const d of [3,4,5]){
  const text=readFileSync(join(data,`SixPackedPilot${d}.lean`),'utf8');
  for(const match of text.matchAll(/^def (case(\d+)_[^ ]+) : Certificate := (\{.*\})$/gm)){
    rows.push(exactPilotEvaluation({row:match[1],n:Number(match[2]),literal:match[3]},weights));
  }
}
if(rows.length!==21) throw Error('incomplete numeric case inventory');
console.log(JSON.stringify(rows,null,2));
