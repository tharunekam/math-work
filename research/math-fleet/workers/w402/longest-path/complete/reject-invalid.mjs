import { verify } from './verify.mjs';
const fixtures=[
  [[1],'false geometric close'],
  [[23,1],'invalid back-reference'],
  [[2,23,1],'use of an open branch'],
  [[2,2,3,1],'unused suffix/open branch'],
  [[2,2],'truncated trace']
];
for(const [wire,expected] of fixtures) {
  let actual='';
  try {verify(3,Uint8Array.from(wire));} catch(e) {actual=e.message;}
  if(actual!==expected)throw Error(JSON.stringify({wire,expected,actual}));
  console.log(JSON.stringify({wire,rejected:actual}));
}
