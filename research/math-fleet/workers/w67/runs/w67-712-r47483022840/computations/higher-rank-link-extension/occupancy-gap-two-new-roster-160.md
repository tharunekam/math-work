# Gap-two exact-count coverage extension: indices 120..159

Disjoint W67 lower strand. Same q,p, labelled masses, directed 64-bin lower sum and 16-bin independent-parent upper. Previous whole numerator and three old rosters pinned, not rerun. New roster disjoint from all three. No claim of exact extremal equality or Lean proof. Inputs at 5d59f95e5ea19d6b02b1b17983a3dfc66d8f2826:
- occupancy-full-partition-harris.md (03861eff2baa73e4eb662049bc66e309ff0bbfe5)
- occupancy-gap-two-widened-coverage.md (5c291571dad7564ffe058880ae42c9167b064d98)
- occupancy-gap-two-new-roster-80.md (09898eee4dccd45bc36f22bd47b79e740f655e67)
- occupancy-gap-two-exact-class-count.md (d15b20a15ecd72aabf561ab49e04cd3d336219c3)
- occupancy-selected-retention-harris.md (de11cd207946ddf745c90c23a35c9eb035f5f42d)
- occupancy-gap-two-new-roster-120.md (25ed511f97ea00a7d79eb671c6829c4625ddeeef)

## Replay (Node.js)
```js
const fs=require('node:fs');
const [f,w,t,g,s,z]=process.argv.slice(2).map(p=>fs.readFileSync(p,'utf8'));
const receipt=d=>JSON.parse(d.split('\x60\x60\x60json\n')[1].split('\n\x60\x60\x60')[0]);
const input=JSON.parse(f.split('\n').find(x=>x.startsWith('const input=')).slice(12,-1));
const code=w.split('\x60\x60\x60js\n')[1].split('const fs=require')[0];
const patch=code.replace('.slice(0,40)','.slice(120,160)').replace('const i=tested.indexOf(a),','const i=120+tested.indexOf(a),').replace("if(BigInt(base.upperNumerator)-delta!==BigInt(reference.upperNumerator))throw Error('32-bin baseline mismatch '+r+' '+delta);","if(delta!==0n)throw Error('overlap first 24');");
const fn=eval('('+patch.trim()+')'),prev=receipt(z),old1=receipt(w),old2=receipt(t),out=fn(input,receipt(s),receipt(g),prev);
for(const row of out.results){const olds=[prev,old1,old2].flatMap(v=>v.results.find(x=>x.r===row.r).details);if(row.details.some(v=>olds.some(x=>x.type===v.type)))throw Error('overlap');const den=BigInt(row.upperDenominator);row.lower15=String((den-BigInt(row.upperNumerator))*10n**15n/den);row.previous15=prev.results.find(x=>x.r===row.r).lower15;row.disjoint=true;}
console.log(JSON.stringify(out,null,2));
```

## Executed receipt
```json
{
  "scale": "1000000000000000000000000000000",
  "priorityBins": 64,
  "centralChecks": 455,
  "classChecks": 4103,
  "childChecks": 6593,
  "probabilityChecks": 16928,
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "previous": 919098000,
      "lower": 919098000,
      "upperNumerator": "27882812567410541194648177682932039254622280762353440",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "reproduced32BinSaving": "0",
      "additionalSavingNumerator": "2995311448864724323438689835102944",
      "testedTypes": 11,
      "improvedTypes": 2,
      "nonzeroCountStates": 1337,
      "details": [
        {
          "type": "10,2,2",
          "index": 120,
          "skip": false,
          "U": "0",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "11,2,1",
          "index": 121,
          "skip": false,
          "U": "1",
          "L32": "2452145263009634033497",
          "L64": "3693598760935091253631",
          "gain": "418571140276161632690883912960"
        },
        {
          "type": "12,1,1",
          "index": 122,
          "skip": false,
          "U": "236214661604444993772",
          "L32": "260027759706022179273345045",
          "L64": "317134359173965345914998371",
          "gain": "2994892877724448161805998951189984"
        },
        {
          "type": "8,6",
          "index": 123,
          "skip": false,
          "U": "0",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "9,5",
          "index": 124,
          "skip": false,
          "U": "0",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "7,7",
          "index": 125,
          "skip": false,
          "U": "0",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "10,4",
          "index": 126,
          "skip": false,
          "U": "0",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "11,3",
          "index": 127,
          "skip": false,
          "U": "0",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "12,2",
          "index": 128,
          "skip": false,
          "U": "0",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "13,1",
          "index": 129,
          "skip": false,
          "U": "0",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "14",
          "index": 130,
          "skip": false,
          "U": "0",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        }
      ],
      "lower15": "919098000364295",
      "previous15": "919098000364295",
      "disjoint": true
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "previous": 953146836,
      "lower": 953146836,
      "upperNumerator": "36340622291906185196534128320455742632564132418659196403343154200800",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "reproduced32BinSaving": "0",
      "additionalSavingNumerator": "2193456948857770132648666997220104072456973242563584000",
      "testedTypes": 40,
      "improvedTypes": 28,
      "nonzeroCountStates": 809889,
      "details": [
        {
          "type": "7,2,2,2,2,1,1,1,1,1",
          "index": 120,
          "skip": false,
          "U": "1",
          "L32": "13501729861",
          "L64": "25117824207",
          "gain": "4309791460612997427329374827623669760000"
        },
        {
          "type": "3,3,3,3,2,2,2,1,1",
          "index": 121,
          "skip": false,
          "U": "1",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "5,4,3,2,2,1,1,1,1",
          "index": 122,
          "skip": false,
          "U": "1",
          "L32": "50302209",
          "L64": "94928680",
          "gain": "14432535215351955216654321569587200000"
        },
        {
          "type": "4,4,3,3,2,1,1,1,1",
          "index": 123,
          "skip": false,
          "U": "1",
          "L32": "16261895",
          "L64": "30533250",
          "gain": "3868449767356482713256719003136000000"
        },
        {
          "type": "3,3,3,2,2,2,2,2,1",
          "index": 124,
          "skip": false,
          "U": "1",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "6,5,1,1,1,1,1,1,1,1,1",
          "index": 125,
          "skip": false,
          "U": "1305167129643282397742",
          "L32": "508459966403129446344472",
          "L64": "705639492776570935818374",
          "gain": "69825479722244798947134148964118676870006461628416000"
        },
        {
          "type": "5,3,2,2,2,2,2,1,1",
          "index": 126,
          "skip": false,
          "U": "1",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "6,4,3,1,1,1,1,1,1,1",
          "index": 127,
          "skip": false,
          "U": "969179",
          "L32": "20413141798061022707",
          "L64": "32895302187450308611",
          "gain": "2508566405522896833365837382290222234033848320000"
        },
        {
          "type": "4,3,2,2,2,2,2,2,1",
          "index": 128,
          "skip": false,
          "U": "1",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "5,4,2,2,2,2,1,1,1",
          "index": 129,
          "skip": false,
          "U": "1",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "7,4,1,1,1,1,1,1,1,1,1",
          "index": 130,
          "skip": false,
          "U": "1328666163282164000521",
          "L32": "506702087726640507315636",
          "L64": "703109008021982364357648",
          "gain": "49694489884794471003700422257553138454962689187840000"
        },
        {
          "type": "5,3,3,3,2,1,1,1,1",
          "index": 131,
          "skip": false,
          "U": "1",
          "L32": "16699599",
          "L64": "31306280",
          "gain": "2115407898920893574605909664563200000"
        },
        {
          "type": "5,4,4,1,1,1,1,1,1,1",
          "index": 132,
          "skip": false,
          "U": "1080074",
          "L32": "21478846215458498345",
          "L64": "34629122404922094280",
          "gain": "1980589491685884176412888510382416990788689920000"
        },
        {
          "type": "4,4,2,2,2,2,2,1,1",
          "index": 133,
          "skip": false,
          "U": "1",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "6,3,2,2,2,2,1,1,1",
          "index": 134,
          "skip": false,
          "U": "1",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "6,3,3,2,2,1,1,1,1",
          "index": 135,
          "skip": false,
          "U": "1",
          "L32": "56849002",
          "L64": "107254033",
          "gain": "5435475735169156120072029860659200000"
        },
        {
          "type": "5,5,3,1,1,1,1,1,1,1",
          "index": 136,
          "skip": false,
          "U": "771069",
          "L32": "19239557995226260318",
          "L64": "30981851007431633432",
          "gain": "1417588995084098828640395953611682555765014528000"
        },
        {
          "type": "6,5,2,1,1,1,1,1,1,1",
          "index": 137,
          "skip": false,
          "U": "181144361",
          "L32": "84299501881708601625",
          "L64": "138063003074299183966",
          "gain": "6317136885694468816156426493314637952863354880000"
        },
        {
          "type": "3,3,3,3,3,2,1,1,1",
          "index": 138,
          "skip": false,
          "U": "1",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "8,3,1,1,1,1,1,1,1,1,1",
          "index": 139,
          "skip": false,
          "U": "1363633786687336377118",
          "L32": "513249484574544008833527",
          "L64": "711913795267990808861070",
          "gain": "25157749302901735626267128722719923165804222545920000"
        },
        {
          "type": "7,4,2,1,1,1,1,1,1,1",
          "index": 140,
          "skip": false,
          "U": "176472280",
          "L32": "83323579658646470963",
          "L64": "136429716096973996996",
          "gain": "4458860771997535223504917964325610186055024640000"
        },
        {
          "type": "4,4,4,2,2,1,1,1,1",
          "index": 141,
          "skip": false,
          "U": "1",
          "L32": "40824215",
          "L64": "76829412",
          "gain": "2433500584142598073097262043776000000"
        },
        {
          "type": "8,2,2,2,1,1,1,1,1,1",
          "index": 142,
          "skip": false,
          "U": "1",
          "L32": "4257006547039365",
          "L64": "7593501646601860",
          "gain": "217152623599578690568054977043462451005440000"
        },
        {
          "type": "4,3,3,3,3,1,1,1,1",
          "index": 143,
          "skip": false,
          "U": "1",
          "L32": "2458138",
          "L64": "4503433",
          "gain": "126792930062756175213214162944000000"
        },
        {
          "type": "6,4,2,2,2,1,1,1,1",
          "index": 144,
          "skip": false,
          "U": "1",
          "L32": "99307117",
          "L64": "186524051",
          "gain": "4726381511701482861726453795840000000"
        },
        {
          "type": "7,3,3,1,1,1,1,1,1,1",
          "index": 145,
          "skip": false,
          "U": "1040718",
          "L32": "20761021586288085183",
          "L64": "33428191984189865533",
          "gain": "728344030325226962874530566165637891995238400000"
        },
        {
          "type": "5,4,3,3,1,1,1,1,1",
          "index": 146,
          "skip": false,
          "U": "1",
          "L32": "9860103433776",
          "L64": "17225125509613",
          "gain": "349177555367761915612756495777182842880000"
        },
        {
          "type": "6,4,3,2,1,1,1,1,1",
          "index": 147,
          "skip": false,
          "U": "1",
          "L32": "52175770794809",
          "L64": "92987793354513",
          "gain": "1884993542976076398150622187189277818880000"
        },
        {
          "type": "9,1,1,1,1,1,1,1,1,1,1,1",
          "index": 148,
          "skip": false,
          "U": "37595100634496424750050678",
          "L32": "133486801646641569104332971",
          "L64": "160244077667833120552147533",
          "gain": "2026505346242899970700923849283638339661327648215040000"
        },
        {
          "type": "8,3,2,1,1,1,1,1,1,1",
          "index": 149,
          "skip": false,
          "U": "238768207",
          "L32": "92385567563593398574",
          "L64": "151375985803980036827",
          "gain": "2473670928274406434583938447409894454433382400000"
        },
        {
          "type": "5,4,4,2,1,1,1,1,1",
          "index": 150,
          "skip": false,
          "U": "1",
          "L32": "46355227028871",
          "L64": "82500702642000",
          "gain": "1254304082512230743427161266998715576320000"
        },
        {
          "type": "5,5,2,2,2,1,1,1,1",
          "index": 151,
          "skip": false,
          "U": "1",
          "L32": "101008189",
          "L64": "189705453",
          "gain": "2884197531637683490211810491023360000"
        },
        {
          "type": "7,3,2,2,2,1,1,1,1",
          "index": 152,
          "skip": false,
          "U": "1",
          "L32": "118027553",
          "L64": "222131687",
          "gain": "3216372959866811864668089878937600000"
        },
        {
          "type": "5,5,3,2,1,1,1,1,1",
          "index": 153,
          "skip": false,
          "U": "1",
          "L32": "50013355884245",
          "L64": "89066047841751",
          "gain": "1083296542633468128122534848537178112000000"
        },
        {
          "type": "9,2,1,1,1,1,1,1,1,1,1",
          "index": 154,
          "skip": false,
          "U": "8031506584076905231825",
          "L32": "1355460081751126693021514",
          "L64": "1893643235716014954617502",
          "gain": "22253998725540396301234100440500881972358815600640000"
        },
        {
          "type": "3,3,2,2,2,2,2,2,2",
          "index": 155,
          "skip": false,
          "U": "0",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "2,2,2,2,2,2,2,2,2,2",
          "index": 156,
          "skip": false,
          "U": "0",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "4,4,4,3,1,1,1,1,1",
          "index": 157,
          "skip": false,
          "U": "1",
          "L32": "10264021952419",
          "L64": "17928447186434",
          "gain": "151431198488833655640141507644571340800000"
        },
        {
          "type": "6,2,2,2,2,2,2,1,1",
          "index": 158,
          "skip": false,
          "U": "1",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        },
        {
          "type": "5,2,2,2,2,2,2,2,1",
          "index": 159,
          "skip": false,
          "U": "1",
          "L32": "0",
          "L64": "0",
          "gain": "0"
        }
      ],
      "lower15": "953146836792101",
      "previous15": "953146836792099",
      "disjoint": true
    }
  ]
}
```
