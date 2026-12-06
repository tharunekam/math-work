import PhysicalDecisionJoin
namespace Erdos142Interval90.PhysicalDecision.Checked
open FourTermInterval FourTermInterval.Extrema
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def bank94x15 : Certificate := (.split 65 (.leaf [22,23]) (.split 67 (.leaf [23,22]) (.split 63 (.leaf [22,23]) (.leaf [22,23]))))
private theorem bank94x15Ok : bank94x15.check intervalCaps 17 14404449319095 98122604003427028859617280 = true := by decide +kernel

private def bank94x16 : Certificate := (.split 76 (.leaf [16,12,5,12]) (.split 78 (.split 68 (.split 82 (.split 62 (.leaf [22,23]) (.split 83 (.leaf [22,23]) (.leaf [22,23]))) (.split 79 (.leaf [12,23,4,1,5]) (.leaf [22,23]))) (.split 62 (.leaf [22,23]) (.leaf [1,7,23,14]))) (.leaf [16,12,1,1,1,14])))
private theorem bank94x16Ok : bank94x16.check intervalCaps 17 1208925819629033624025271 96913678183812399684911104 = true := by decide +kernel

private def bank94x14 : Certificate := .split 80 bank94x15 bank94x16
private theorem bank94x14Ok : bank94x14.check intervalCaps 17 14404449319095 96913678183812399684911104 = true := split_checked (by decide) bank94x15Ok bank94x16Ok

private def bank94x17 : Certificate := (.split 74 (.leaf [16,12,1,1,1,14]) (.split 72 (.split 82 (.split 68 (.split 88 (.leaf [16,22,7]) (.split 67 (.leaf [23,22]) (.leaf [16,20,1,1,7]))) (.split 71 (.leaf [22,4,1,1,1,16]) (.leaf [22,23]))) (.split 88 (.leaf [16,22,7]) (.leaf [22,4,7,12]))) (.leaf [16,12,5,12])))
private theorem bank94x17Ok : bank94x17.check intervalCaps 17 1180591635121860622519 96912497592191682273607680 = true := by decide +kernel

private def bank94x13 : Certificate := .split 70 bank94x14 bank94x17
private theorem bank94x13Ok : bank94x13.check intervalCaps 17 14404449319095 96912497592191682273607680 = true := split_checked (by decide) bank94x14Ok bank94x17Ok

private def bank94x20 : Certificate := (.split 70 (.split 82 (.leaf [16,20,1,1,7]) (.split 68 (.leaf [4,23,18]) (.leaf [1,16,22,1,5]))) (.split 80 (.split 82 (.leaf [16,16,1,12]) (.split 68 (.split 76 (.split 78 (.leaf [22,23]) (.leaf [22,23])) (.leaf [16,16,1,12])) (.leaf [1,16,18,1,1,1,7]))) (.leaf [22,23])))
private theorem bank94x20Ok : bank94x20.check intervalCaps 17 37778931877361611028663 99294931482799418283917312 = true := by decide +kernel

private def bank94x21 : Certificate := (.split 69 (.split 78 (.split 82 (.split 83 (.leaf [16,16,1,12]) (.split 85 (.leaf [16,16,1,12]) (.leaf [16,16,1,12]))) (.split 80 (.split 68 (.leaf [1,1,23,20]) (.leaf [1,16,22,1,5])) (.leaf [16,16,1,12]))) (.leaf [1,5,23,16])) (.leaf [22,23]))
private theorem bank94x21Ok : bank94x21.check intervalCaps 17 2455630571106619960441015 96877079843570159934504960 = true := by decide +kernel

private def bank94x19 : Certificate := .split 81 bank94x20 bank94x21
private theorem bank94x19Ok : bank94x19.check intervalCaps 17 37778931877361611028663 96877079843570159934504960 = true := split_checked (by decide) bank94x20Ok bank94x21Ok

private def bank94x22 : Certificate := (.split 79 (.split 67 (.leaf [23,22]) (.leaf [22,23])) (.leaf [23,22]))
private theorem bank94x22Ok : bank94x22.check intervalCaps 17 40140115118796433635511 96874718660328725111898112 = true := by decide +kernel

private def bank94x18 : Certificate := .split 71 bank94x19 bank94x22
private theorem bank94x18Ok : bank94x18.check intervalCaps 17 37778931877361611028663 96874718660328725111898112 = true := split_checked (by decide) bank94x19Ok bank94x22Ok

private def bank94x12 : Certificate := .split 75 bank94x13 bank94x18
private theorem bank94x12Ok : bank94x12.check intervalCaps 17 14404449319095 96874718660328725111898112 = true := split_checked (by decide) bank94x13Ok bank94x18Ok

private def bank94x24 : Certificate := (.split 79 (.split 72 (.leaf [22,4,1,1,1,16]) (.split 82 (.split 67 (.leaf [23,22]) (.leaf [22,23])) (.leaf [23,22]))) (.split 81 (.split 78 (.split 82 (.leaf [16,20,1,1,7]) (.split 72 (.leaf [22,4,1,1,1,16]) (.leaf [23,22]))) (.split 82 (.leaf [16,18,4,7]) (.split 72 (.leaf [22,4,1,1,1,16]) (.leaf [23,22])))) (.leaf [16,22,7])))
private theorem bank94x24Ok : bank94x24.check intervalCaps 17 151115727466233096157367 96725964116118331287666688 = true := by decide +kernel

private def bank94x25 : Certificate := (.split 74 (.split 83 (.leaf [16,22,7]) (.leaf [22,22,1])) (.split 83 (.leaf [16,22,7]) (.leaf [22,22,1])))
private theorem bank94x25Ok : bank94x25.check intervalCaps 17 153476910707667918764215 96723602932876896465059840 = true := by decide +kernel

private def bank94x23 : Certificate := .split 71 bank94x24 bank94x25
private theorem bank94x23Ok : bank94x23.check intervalCaps 17 151115727466233096157367 96723602932876896465059840 = true := split_checked (by decide) bank94x24Ok bank94x25Ok

private def bank94x11 : Certificate := .split 77 bank94x12 bank94x23
private theorem bank94x11Ok : bank94x11.check intervalCaps 17 14404449319095 96723602932876896465059840 = true := split_checked (by decide) bank94x12Ok bank94x23Ok

private def bank94x29 : Certificate := (.split 78 (.split 79 (.leaf [16,14,5,4,1,5]) (.split 67 (.leaf [23,22]) (.leaf [1,16,14,1,1,1,4,7]))) (.split 68 (.split 83 (.leaf [16,22,7]) (.leaf [16,22,7])) (.leaf [22,23])))
private theorem bank94x29Ok : bank94x29.check intervalCaps 17 9444732980143739746487 96943192974330334967496704 = true := by decide +kernel

private def bank94x30 : Certificate := (.split 79 (.split 74 (.split 70 (.split 78 (.leaf [16,16,1,1,1,4,1,5]) (.split 83 (.leaf [16,22,7]) (.leaf [4,23,18]))) (.leaf [23,22])) (.split 78 (.leaf [16,14,5,4,1,5]) (.split 83 (.leaf [22,4,1,18]) (.leaf [22,23])))) (.split 67 (.leaf [23,22]) (.leaf [1,16,20,1,7])))
private theorem bank94x30Ok : bank94x30.check intervalCaps 17 85002596706058063165623 96867635110604420644077568 = true := by decide +kernel

private def bank94x28 : Certificate := .split 76 bank94x29 bank94x30
private theorem bank94x28Ok : bank94x28.check intervalCaps 17 9444732980143739746487 96867635110604420644077568 = true := split_checked (by decide) bank94x29Ok bank94x30Ok

private def bank94x31 : Certificate := (.split 69 (.split 72 (.split 79 (.split 68 (.leaf [1,1,23,20]) (.split 78 (.leaf [16,16,1,1,1,4,1,5]) (.leaf [22,23]))) (.split 67 (.leaf [23,22]) (.leaf [1,16,22,1,5]))) (.split 79 (.split 68 (.leaf [1,1,23,20]) (.split 78 (.leaf [16,16,1,1,1,4,1,5]) (.leaf [22,23]))) (.split 67 (.leaf [23,22]) (.leaf [1,16,22,1,5])))) (.leaf [23,22]))
private theorem bank94x31Ok : bank94x31.check intervalCaps 17 11805916221578562353335 96865273927362985821470720 = true := by decide +kernel

private def bank94x27 : Certificate := .split 71 bank94x28 bank94x31
private theorem bank94x27Ok : bank94x27.check intervalCaps 17 9444732980143739746487 96865273927362985821470720 = true := split_checked (by decide) bank94x28Ok bank94x31Ok

private def bank94x36 : Certificate := (.split 79 (.split 72 (.split 78 (.split 67 (.leaf [22,23]) (.split 70 (.leaf [22,23]) (.leaf [22,23]))) (.split 83 (.leaf [16,22,7]) (.leaf [22,23]))) (.split 67 (.leaf [23,22]) (.leaf [22,23]))) (.split 76 (.split 67 (.leaf [23,22]) (.leaf [1,16,22,1,5])) (.leaf [4,23,18])))
private theorem bank94x36Ok : bank94x36.check intervalCaps 17 160560460431972386584759 99172740250055166214012928 = true := by decide +kernel

private def bank94x37 : Certificate := (.split 74 (.split 83 (.leaf [16,22,7]) (.leaf [22,22,1])) (.leaf [1,1,23,20]))
private theorem bank94x37Ok : bank94x37.check intervalCaps 17 162921643673407209191607 99170379066813731391406080 = true := by decide +kernel

private def bank94x35 : Certificate := .split 71 bank94x36 bank94x37
private theorem bank94x35Ok : bank94x35.check intervalCaps 17 160560460431972386584759 99170379066813731391406080 = true := split_checked (by decide) bank94x36Ok bank94x37Ok

private def bank94x38 : Certificate := (.leaf [16,22,7])
private theorem bank94x38Ok : bank94x38.check intervalCaps 17 2578412099661230735997111 96752527427584473041993728 = true := by decide +kernel

private def bank94x34 : Certificate := .split 81 bank94x35 bank94x38
private theorem bank94x34Ok : bank94x34.check intervalCaps 17 160560460431972386584759 96752527427584473041993728 = true := split_checked (by decide) bank94x35Ok bank94x38Ok

private def bank94x39 : Certificate := (.leaf [22,23])
private theorem bank94x39Ok : bank94x39.check intervalCaps 17 161150756242331092236471 96751937131774114336342016 = true := by decide +kernel

private def bank94x33 : Certificate := .split 69 bank94x34 bank94x39
private theorem bank94x33Ok : bank94x33.check intervalCaps 17 160560460431972386584759 96751937131774114336342016 = true := split_checked (by decide) bank94x34Ok bank94x39Ok

private def bank94x41 : Certificate := (.split 69 (.split 78 (.split 81 (.split 82 (.leaf [1,14,18,12]) (.split 72 (.split 68 (.leaf [22,23]) (.leaf [22,23])) (.leaf [22,23]))) (.leaf [16,22,7])) (.split 81 (.split 68 (.leaf [1,1,23,20]) (.leaf [22,23])) (.leaf [16,22,7]))) (.leaf [22,23]))
private theorem bank94x41Ok : bank94x41.check intervalCaps 17 198339392294929548294327 96733047665842635755487232 = true := by decide +kernel

private def bank94x42 : Certificate := (.split 81 (.split 80 (.leaf [16,18,4,7]) (.leaf [16,22,7])) (.leaf [16,22,7]))
private theorem bank94x42Ok : bank94x42.check intervalCaps 17 217228858226408129149111 96714158199911157174632448 = true := by decide +kernel

private def bank94x40 : Certificate := .split 74 bank94x41 bank94x42
private theorem bank94x40Ok : bank94x40.check intervalCaps 17 198339392294929548294327 96714158199911157174632448 = true := split_checked (by decide) bank94x41Ok bank94x42Ok

private def bank94x32 : Certificate := .split 75 bank94x33 bank94x40
private theorem bank94x32Ok : bank94x32.check intervalCaps 17 160560460431972386584759 96714158199911157174632448 = true := split_checked (by decide) bank94x33Ok bank94x40Ok

private def bank94x26 : Certificate := .split 77 bank94x27 bank94x32
private theorem bank94x26Ok : bank94x26.check intervalCaps 17 9444732980143739746487 96714158199911157174632448 = true := split_checked (by decide) bank94x27Ok bank94x32Ok

private def bank94x10 : Certificate := .split 73 bank94x11 bank94x26
private theorem bank94x10Ok : bank94x10.check intervalCaps 17 14404449319095 96714158199911157174632448 = true := split_checked (by decide) bank94x11Ok bank94x26Ok

private def bank94x43 : Certificate := (.leaf [22,23])
private theorem bank94x43Ok : bank94x43.check intervalCaps 17 77371252455350671630514359 19342905744574889993437184 = true := by decide +kernel

private def bank94x9 : Certificate := .split 86 bank94x10 bank94x43
private theorem bank94x9Ok : bank94x9.check intervalCaps 17 14404449319095 19342905744574889993437184 = true := split_checked (by decide) bank94x10Ok bank94x43Ok

private def bank94x44 : Certificate := (.leaf [16,23,1,4,1])
private theorem bank94x44Ok : bank94x44.check intervalCaps 17 73786990699287525559 19342831957598595155230720 = true := by decide +kernel

private def bank94x8 : Certificate := .split 66 bank94x9 bank94x44
private theorem bank94x8Ok : bank94x8.check intervalCaps 17 14404449319095 19342831957598595155230720 = true := split_checked (by decide) bank94x9Ok bank94x44Ok

private def bank94x45 : Certificate := (.split 86 (.split 66 (.leaf [22,23]) (.leaf [18,22,5])) (.leaf [22,23]))
private theorem bank94x45Ok : bank94x45.check intervalCaps 17 19342813113848471244617911 18843764528359931904 = true := by decide +kernel

private def bank94x7 : Certificate := .split 84 bank94x8 bank94x45
private theorem bank94x7Ok : bank94x7.check intervalCaps 17 14404449319095 18843764528359931904 = true := split_checked (by decide) bank94x8Ok bank94x45Ok

private def bank94x46 : Certificate := (.split 66 (.split 62 (.leaf [18,22,5]) (.leaf [16,22,7])) (.leaf [16,22,7]))
private theorem bank94x46Ok : bank94x46.check intervalCaps 17 18446758478158870711 397020454650380288 = true := by decide +kernel

private def bank94x6 : Certificate := .split 64 bank94x7 bank94x46
private theorem bank94x6Ok : bank94x6.check intervalCaps 17 14404449319095 397020454650380288 = true := split_checked (by decide) bank94x7Ok bank94x46Ok

private def bank94x51 : Certificate := (.leaf [1,16,22,1,4,1])
private theorem bank94x51Ok : bank94x51.check intervalCaps 17 72071998487247031 638312853834074147780558848 = true := by decide +kernel

private def bank94x53 : Certificate := (.split 88 (.leaf [16,22,7]) (.split 79 (.split 74 (.split 63 (.leaf [20,4,1,20]) (.split 65 (.split 70 (.leaf [22,23]) (.leaf [22,23])) (.split 70 (.leaf [22,23]) (.leaf [22,23])))) (.split 83 (.leaf [16,22,7]) (.split 68 (.leaf [5,23,16,1]) (.leaf [1,20,16,1,7])))) (.leaf [16,7,5,16,1])))
private theorem bank94x53Ok : bank94x53.check intervalCaps 17 2377915007700940983 638315212711472573389471744 = true := by decide +kernel

private def bank94x55 : Certificate := (.split 79 (.split 74 (.split 63 (.leaf [22,22,1]) (.split 67 (.split 77 (.leaf [22,23]) (.leaf [22,23])) (.leaf [22,23]))) (.split 68 (.split 77 (.split 65 (.leaf [22,23]) (.leaf [22,23])) (.leaf [16,18,4,7])) (.leaf [22,22,1]))) (.split 75 (.split 63 (.leaf [22,22,1]) (.leaf [16,22,7])) (.leaf [16,22,7])))
private theorem bank94x55Ok : bank94x55.check intervalCaps 17 2363561156442523547831 638317573894714008212078592 = true := by decide +kernel

private def bank94x56 : Certificate := (.leaf [16,22,7])
private theorem bank94x56Ok : bank94x56.check intervalCaps 17 7085927639312168761527 638312851528231138566864896 = true := by decide +kernel

private def bank94x54 : Certificate := .split 72 bank94x55 bank94x56
private theorem bank94x54Ok : bank94x54.check intervalCaps 17 2363561156442523547831 638312851528231138566864896 = true := split_checked (by decide) bank94x55Ok bank94x56Ok

private def bank94x52 : Certificate := .split 71 bank94x53 bank94x54
private theorem bank94x52Ok : bank94x52.check intervalCaps 17 2377915007700940983 638312851528231138566864896 = true := split_checked (by decide) bank94x53Ok bank94x54Ok

private def bank94x50 : Certificate := .split 61 bank94x51 bank94x52
private theorem bank94x50Ok : bank94x50.check intervalCaps 17 72071998487247031 638312851528231138566864896 = true := split_checked (by decide) bank94x51Ok bank94x52Ok

private def bank94x61 : Certificate := (.split 83 (.split 62 (.leaf [23,22]) (.split 68 (.leaf [1,1,23,20]) (.leaf [1,1,1,7,23,4,1,7]))) (.split 85 (.split 65 (.leaf [23,22]) (.leaf [1,1,1,7,23,4,1,7])) (.split 65 (.leaf [23,22]) (.leaf [1,1,1,7,23,4,1,7]))))
private theorem bank94x61Ok : bank94x61.check intervalCaps 17 618970019714762135936809143 96870070008764556266962944 = true := by decide +kernel

private def bank94x62 : Certificate := (.split 83 (.split 81 (.leaf [16,20,1,1,7]) (.leaf [16,22,7])) (.split 81 (.split 74 (.leaf [1,1,7,23,4,1,1,7]) (.leaf [5,23,7,1,1,1,7])) (.split 74 (.leaf [22,23]) (.leaf [22,23]))))
private theorem bank94x62Ok : bank94x62.check intervalCaps 17 619121135442213964583647415 96718954281312727620124672 = true := by decide +kernel

private def bank94x60 : Certificate := .split 77 bank94x61 bank94x62
private theorem bank94x60Ok : bank94x60.check intervalCaps 17 618970019714762135936809143 96718954281312727620124672 = true := split_checked (by decide) bank94x61Ok bank94x62Ok

private def bank94x63 : Certificate := (.split 74 (.split 77 (.leaf [1,1,23,4,4,4,1,7]) (.split 81 (.leaf [16,20,1,1,7]) (.leaf [16,22,7]))) (.split 68 (.leaf [1,1,23,20]) (.leaf [23,22])))
private theorem bank94x63Ok : bank94x63.check intervalCaps 17 618974742081245005582022839 96714231914829857974910976 = true := by decide +kernel

private def bank94x59 : Certificate := .split 72 bank94x60 bank94x63
private theorem bank94x59Ok : bank94x59.check intervalCaps 17 618970019714762135936809143 96714231914829857974910976 = true := split_checked (by decide) bank94x60Ok bank94x63Ok

private def bank94x67 : Certificate := (.split 79 (.split 74 (.leaf [22,23]) (.split 83 (.leaf [22,23]) (.leaf [22,23]))) (.split 73 (.split 83 (.leaf [22,23]) (.split 87 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [22,23])))
private theorem bank94x67Ok : bank94x67.check intervalCaps 17 618970167288714725613222071 99139019529830831115730944 = true := by decide +kernel

private def bank94x68 : Certificate := (.split 85 (.split 74 (.split 65 (.leaf [22,23]) (.leaf [22,23])) (.leaf [16,22,7])) (.split 83 (.split 73 (.leaf [22,23]) (.leaf [22,23])) (.leaf [22,23])))
private theorem bank94x68Ok : bank94x68.check intervalCaps 17 621388018927943983962634423 96721167890601572766318592 = true := by decide +kernel

private def bank94x66 : Certificate := .split 81 bank94x67 bank94x68
private theorem bank94x66Ok : bank94x66.check intervalCaps 17 618970167288714725613222071 96721167890601572766318592 = true := split_checked (by decide) bank94x67Ok bank94x68Ok

private def bank94x69 : Certificate := (.split 75 (.split 77 (.split 62 (.split 65 (.leaf [22,23]) (.split 74 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [16,14,1,14])) (.split 74 (.split 63 (.leaf [22,23]) (.leaf [22,23])) (.leaf [22,23]))) (.split 77 (.split 62 (.leaf [22,23]) (.leaf [22,23])) (.leaf [22,23])))
private theorem bank94x69Ok : bank94x69.check intervalCaps 17 618972528471956160435828919 96718806707360137943711744 = true := by decide +kernel

private def bank94x65 : Certificate := .split 71 bank94x66 bank94x69
private theorem bank94x65Ok : bank94x65.check intervalCaps 17 618970167288714725613222071 96718806707360137943711744 = true := split_checked (by decide) bank94x66Ok bank94x69Ok

private def bank94x71 : Certificate := (.split 73 (.split 71 (.split 74 (.leaf [22,23]) (.split 68 (.leaf [22,23]) (.leaf [22,23]))) (.split 75 (.leaf [16,12,1,16]) (.leaf [22,23]))) (.split 71 (.split 79 (.leaf [1,14,16,14]) (.leaf [1,16,14,14])) (.split 79 (.leaf [22,23]) (.leaf [22,23]))))
private theorem bank94x71Ok : bank94x71.check intervalCaps 17 618974889655197595258435767 96865200068329096945336320 = true := by decide +kernel

private def bank94x72 : Certificate := (.split 71 (.split 81 (.leaf [4,23,4,14]) (.leaf [4,23,4,14])) (.leaf [16,22,7]))
private theorem bank94x72Ok : bank94x72.check intervalCaps 17 619126005382649423905274039 96714084340877268298498048 = true := by decide +kernel

private def bank94x70 : Certificate := .split 77 bank94x71 bank94x72
private theorem bank94x70Ok : bank94x70.check intervalCaps 17 618974889655197595258435767 96714084340877268298498048 = true := split_checked (by decide) bank94x71Ok bank94x72Ok

private def bank94x64 : Certificate := .split 72 bank94x65 bank94x70
private theorem bank94x64Ok : bank94x64.check intervalCaps 17 618970167288714725613222071 96714084340877268298498048 = true := split_checked (by decide) bank94x65Ok bank94x70Ok

private def bank94x58 : Certificate := .split 67 bank94x59 bank94x64
private theorem bank94x58Ok : bank94x58.check intervalCaps 17 618970019714762135936809143 96714084340877268298498048 = true := split_checked (by decide) bank94x59Ok bank94x64Ok

private def bank94x74 : Certificate := (.split 83 (.leaf [1,16,20,1,7]) (.split 77 (.split 65 (.leaf [22,23]) (.split 79 (.leaf [1,16,12,16]) (.split 85 (.leaf [22,23]) (.leaf [22,23])))) (.split 81 (.leaf [1,16,18,1,1,1,7]) (.leaf [1,16,14,14]))))
private theorem bank94x74Ok : bank94x74.check intervalCaps 17 696341272170098403118004407 328827841706886069842083840 = true := by decide +kernel

private def bank94x75 : Certificate := (.split 83 (.leaf [1,16,20,1,7]) (.split 78 (.split 77 (.leaf [1,16,14,14]) (.split 81 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [23,22])))
private theorem bank94x75Ok : bank94x75.check intervalCaps 17 1005826281991443471842785463 19342831885541001117302784 = true := by decide +kernel

private def bank94x73 : Certificate := .split 88 bank94x74 bank94x75
private theorem bank94x73Ok : bank94x73.check intervalCaps 17 696341272170098403118004407 19342831885541001117302784 = true := split_checked (by decide) bank94x74Ok bank94x75Ok

private def bank94x57 : Certificate := .split 86 bank94x58 bank94x73
private theorem bank94x57Ok : bank94x57.check intervalCaps 17 618970019714762135936809143 19342831885541001117302784 = true := split_checked (by decide) bank94x58Ok bank94x73Ok

private def bank94x49 : Certificate := .split 89 bank94x50 bank94x57
private theorem bank94x49Ok : bank94x49.check intervalCaps 17 72071998487247031 19342831885541001117302784 = true := split_checked (by decide) bank94x50Ok bank94x57Ok

private def bank94x78 : Certificate := (.leaf [20,4,1,1,18,1])
private theorem bank94x78Ok : bank94x78.check intervalCaps 17 19342813185906065282545847 696341290869733338952761344 = true := by decide +kernel

private def bank94x81 : Certificate := (.split 72 (.split 77 (.leaf [1,1,1,7,23,12]) (.split 81 (.leaf [1,14,23,7]) (.split 79 (.leaf [22,23]) (.leaf [22,23])))) (.split 77 (.leaf [4,7,23,7,4]) (.split 81 (.split 71 (.leaf [22,23]) (.leaf [22,23])) (.leaf [18,22,5]))))
private theorem bank94x81Ok : bank94x81.check intervalCaps 17 638312832828596202732107959 77692392147878337377730560 = true := by decide +kernel

private def bank94x82 : Certificate := (.split 83 (.split 72 (.split 71 (.leaf [22,23]) (.split 77 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [1,1,1,23,5,14])) (.leaf [22,23]))
private theorem bank94x82Ok : bank94x82.check intervalCaps 17 638331722294527681312962743 77673502681946858796875776 = true := by decide +kernel

private def bank94x80 : Certificate := .split 74 bank94x81 bank94x82
private theorem bank94x80Ok : bank94x80.check intervalCaps 17 638312832828596202732107959 77673502681946858796875776 = true := split_checked (by decide) bank94x81Ok bank94x82Ok

private def bank94x83 : Certificate := (.leaf [23,22])
private theorem bank94x83Ok : bank94x83.check intervalCaps 17 638615064283499860025784503 77371271227043201503199232 = true := by decide +kernel

private def bank94x79 : Certificate := .split 78 bank94x80 bank94x83
private theorem bank94x79Ok : bank94x79.check intervalCaps 17 638312832828596202732107959 77371271227043201503199232 = true := split_checked (by decide) bank94x80Ok bank94x83Ok

private def bank94x77 : Certificate := .split 89 bank94x78 bank94x79
private theorem bank94x77Ok : bank94x77.check intervalCaps 17 19342813185906065282545847 77371271227043201503199232 = true := split_checked (by decide) bank94x78Ok bank94x79Ok

private def bank94x84 : Certificate := (.leaf [20,4,1,20])
private theorem bank94x84Ok : bank94x84.check intervalCaps 17 96714065641242332463741111 18771706934322003968 = true := by decide +kernel

private def bank94x76 : Certificate := .split 86 bank94x77 bank94x84
private theorem bank94x76Ok : bank94x76.check intervalCaps 17 19342813185906065282545847 18771706934322003968 = true := split_checked (by decide) bank94x77Ok bank94x84Ok

private def bank94x48 : Certificate := .split 84 bank94x49 bank94x76
private theorem bank94x48Ok : bank94x48.check intervalCaps 17 72071998487247031 18771706934322003968 = true := split_checked (by decide) bank94x49Ok bank94x76Ok

private def bank94x90 : Certificate := (.split 74 (.split 71 (.split 81 (.leaf [22,23]) (.split 77 (.leaf [22,23]) (.split 79 (.leaf [22,23]) (.leaf [22,23])))) (.split 85 (.leaf [1,1,23,4,16]) (.leaf [1,1,23,4,16]))) (.split 68 (.leaf [1,1,23,20]) (.leaf [23,22])))
private theorem bank94x90Ok : bank94x90.check intervalCaps 17 18518816072196798647 20551969842712477951852544 = true := by decide +kernel

private def bank94x91 : Certificate := (.split 62 (.split 77 (.split 71 (.leaf [4,23,4,14]) (.split 78 (.leaf [1,1,23,4,16]) (.leaf [1,1,23,4,16]))) (.split 71 (.leaf [4,23,18]) (.split 83 (.leaf [1,1,1,23,5,14]) (.leaf [1,1,1,23,5,14])))) (.leaf [23,22]))
private theorem bank94x91Ok : bank94x91.check intervalCaps 17 27742188109051574455 20551960619340441097076736 = true := by decide +kernel

private def bank94x89 : Certificate := .split 63 bank94x90 bank94x91
private theorem bank94x89Ok : bank94x89.check intervalCaps 17 18518816072196798647 20551960619340441097076736 = true := split_checked (by decide) bank94x90Ok bank94x91Ok

private def bank94x92 : Certificate := (.split 70 (.split 78 (.split 62 (.split 79 (.leaf [1,14,16,14]) (.split 73 (.split 75 (.leaf [22,23]) (.leaf [22,23])) (.leaf [1,16,14,14]))) (.split 63 (.split 74 (.split 77 (.leaf [22,23]) (.leaf [22,23])) (.leaf [1,1,1,23,5,14])) (.leaf [1,16,14,14]))) (.leaf [16,22,7])) (.leaf [1,16,20,1,7]))
private theorem bank94x92Ok : bank94x92.check intervalCaps 17 166092768661873211575 20551813045387851420663808 = true := by decide +kernel

private def bank94x88 : Certificate := .split 67 bank94x89 bank94x92
private theorem bank94x88Ok : bank94x88.check intervalCaps 17 18518816072196798647 20551813045387851420663808 = true := split_checked (by decide) bank94x89Ok bank94x92Ok

private def bank94x95 : Certificate := (.split 78 (.split 62 (.split 79 (.leaf [22,23]) (.split 75 (.leaf [22,23]) (.split 71 (.leaf [22,23]) (.leaf [22,23])))) (.split 63 (.split 71 (.leaf [22,23]) (.leaf [22,23])) (.leaf [22,23]))) (.split 79 (.split 71 (.leaf [16,5,1,23]) (.leaf [16,5,1,23])) (.leaf [16,5,1,23])))
private theorem bank94x95Ok : bank94x95.check intervalCaps 17 1208944338430701371504823 19362957283325418238115840 = true := by decide +kernel

private def bank94x96 : Certificate := (.split 67 (.split 75 (.leaf [16,4,12,5,1,7]) (.leaf [16,4,1,1,1,14,1,7])) (.leaf [1,16,20,1,7]))
private theorem bank94x96Ok : bank94x96.check intervalCaps 17 1210124930051418782808247 19361776691704700826812416 = true := by decide +kernel

private def bank94x94 : Certificate := .split 70 bank94x95 bank94x96
private theorem bank94x94Ok : bank94x94.check intervalCaps 17 1208944338430701371504823 19361776691704700826812416 = true := split_checked (by decide) bank94x95Ok bank94x96Ok

private def bank94x97 : Certificate := (.split 77 (.split 62 (.split 65 (.split 67 (.leaf [23,22]) (.split 70 (.leaf [1,1,1,7,23,4,1,7]) (.leaf [1,1,1,7,23,4,1,7]))) (.leaf [16,22,7])) (.split 65 (.leaf [16,4,5,20]) (.leaf [16,22,7]))) (.leaf [16,22,7]))
private theorem bank94x97Ok : bank94x97.check intervalCaps 17 1227833804362179952359607 19342887225773222245957632 = true := by decide +kernel

private def bank94x93 : Certificate := .split 74 bank94x94 bank94x97
private theorem bank94x93Ok : bank94x93.check intervalCaps 17 1208944338430701371504823 19342887225773222245957632 = true := split_checked (by decide) bank94x94Ok bank94x97Ok

private def bank94x87 : Certificate := .split 80 bank94x88 bank94x93
private theorem bank94x87Ok : bank94x87.check intervalCaps 17 18518816072196798647 19342887225773222245957632 = true := split_checked (by decide) bank94x88Ok bank94x93Ok

private def bank94x98 : Certificate := (.leaf [16,22,7])
private theorem bank94x98Ok : bank94x98.check intervalCaps 17 92305792367035005111 19342813438796927407751168 = true := by decide +kernel

private def bank94x86 : Certificate := .split 66 bank94x87 bank94x98
private theorem bank94x86Ok : bank94x86.check intervalCaps 17 18518816072196798647 19342813438796927407751168 = true := split_checked (by decide) bank94x87Ok bank94x98Ok

private def bank94x103 : Certificate := (.split 79 (.split 77 (.leaf [22,23]) (.split 71 (.leaf [22,23]) (.split 83 (.leaf [22,23]) (.leaf [22,23])))) (.split 75 (.split 81 (.leaf [22,23]) (.split 83 (.leaf [22,23]) (.leaf [22,23]))) (.split 71 (.split 77 (.leaf [22,23]) (.leaf [22,23])) (.leaf [22,23]))))
private theorem bank94x103Ok : bank94x103.check intervalCaps 17 19342831632650138992097463 1530120852388920499896320 = true := by decide +kernel

private def bank94x104 : Certificate := (.split 65 (.split 79 (.leaf [1,1,1,23,5,14]) (.leaf [1,1,1,23,5,14])) (.split 71 (.leaf [4,23,4,14]) (.leaf [1,1,1,23,5,14])))
private theorem bank94x104Ok : bank94x104.check intervalCaps 17 19361721098581617572952247 1511231386457441919041536 = true := by decide +kernel

private def bank94x102 : Certificate := .split 74 bank94x103 bank94x104
private theorem bank94x102Ok : bank94x102.check intervalCaps 17 19342831632650138992097463 1511231386457441919041536 = true := split_checked (by decide) bank94x103Ok bank94x104Ok

private def bank94x105 : Certificate := (.split 81 (.split 71 (.split 89 (.leaf [4,23,4,14]) (.leaf [4,23,18])) (.leaf [16,18,4,7])) (.leaf [18,22,5]))
private theorem bank94x105Ok : bank94x105.check intervalCaps 17 19645063087553796285774007 1208999931553784625364992 = true := by decide +kernel

private def bank94x101 : Certificate := .split 78 bank94x102 bank94x105
private theorem bank94x101Ok : bank94x101.check intervalCaps 17 19342831632650138992097463 1208999931553784625364992 = true := split_checked (by decide) bank94x102Ok bank94x105Ok

private def bank94x108 : Certificate := (.split 79 (.split 77 (.leaf [22,23]) (.split 71 (.leaf [22,23]) (.split 83 (.leaf [22,23]) (.leaf [22,23])))) (.split 75 (.leaf [4,7,23,7,4]) (.split 71 (.leaf [4,7,23,7,4]) (.leaf [22,23]))))
private theorem bank94x108Ok : bank94x108.check intervalCaps 17 20551757452264768166803639 321195032774291325190144 = true := by decide +kernel

private def bank94x109 : Certificate := (.split 77 (.split 65 (.leaf [4,7,23,7,4]) (.split 89 (.leaf [22,23]) (.leaf [22,23]))) (.split 79 (.leaf [22,23]) (.leaf [22,23])))
private theorem bank94x109Ok : bank94x109.check intervalCaps 17 20570646918196246747658423 302305566842812744335360 = true := by decide +kernel

private def bank94x107 : Certificate := .split 74 bank94x108 bank94x109
private theorem bank94x107Ok : bank94x107.check intervalCaps 17 20551757452264768166803639 302305566842812744335360 = true := split_checked (by decide) bank94x108Ok bank94x109Ok

private def bank94x110 : Certificate := (.split 81 (.split 77 (.split 89 (.leaf [16,20,1,1,7]) (.split 74 (.leaf [22,23]) (.leaf [22,23]))) (.split 71 (.split 83 (.leaf [22,23]) (.leaf [22,23])) (.leaf [22,23]))) (.leaf [18,22,5]))
private theorem bank94x110Ok : bank94x110.check intervalCaps 17 20853988907168425460480183 74111939155450658816 = true := by decide +kernel

private def bank94x106 : Certificate := .split 78 bank94x107 bank94x110
private theorem bank94x106Ok : bank94x106.check intervalCaps 17 20551757452264768166803639 74111939155450658816 = true := split_checked (by decide) bank94x107Ok bank94x110Ok

private def bank94x100 : Certificate := .split 80 bank94x101 bank94x106
private theorem bank94x100Ok : bank94x100.check intervalCaps 17 19342831632650138992097463 74111939155450658816 = true := split_checked (by decide) bank94x101Ok bank94x106Ok

private def bank94x111 : Certificate := (.leaf [18,22,5])
private theorem bank94x111Ok : bank94x111.check intervalCaps 17 19342905419626433830303927 324962860612452352 = true := by decide +kernel

private def bank94x99 : Certificate := .split 66 bank94x100 bank94x111
private theorem bank94x99Ok : bank94x99.check intervalCaps 17 19342831632650138992097463 324962860612452352 = true := split_checked (by decide) bank94x100Ok bank94x111Ok

private def bank94x85 : Certificate := .split 84 bank94x86 bank94x99
private theorem bank94x85Ok : bank94x85.check intervalCaps 17 18518816072196798647 324962860612452352 = true := split_checked (by decide) bank94x86Ok bank94x99Ok

private def bank94x47 : Certificate := .split 64 bank94x48 bank94x85
private theorem bank94x47Ok : bank94x47.check intervalCaps 17 72071998487247031 324962860612452352 = true := split_checked (by decide) bank94x48Ok bank94x85Ok

private def bank94x5 : Certificate := .split 56 bank94x6 bank94x47
private theorem bank94x5Ok : bank94x5.check intervalCaps 17 14404449319095 324962860612452352 = true := split_checked (by decide) bank94x6Ok bank94x47Ok

private def bank94x114 : Certificate := (.split 66 (.split 62 (.leaf [18,22,5]) (.leaf [16,22,7])) (.leaf [16,22,7]))
private theorem bank94x114Ok : bank94x114.check intervalCaps 17 288244780601030839 309485009930135147223449600 = true := by decide +kernel

private def bank94x119 : Certificate := (.split 76 (.split 67 (.leaf [1,23,4,1,16]) (.split 65 (.leaf [1,23,4,1,16]) (.split 63 (.leaf [1,23,4,1,16]) (.leaf [22,23])))) (.split 82 (.leaf [16,18,4,7]) (.split 78 (.split 77 (.leaf [22,23]) (.split 72 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [16,18,4,7]))))
private theorem bank94x119Ok : bank94x119.check intervalCaps 17 309485010109589849325811895 19947645067312934072352768 = true := by decide +kernel

private def bank94x120 : Certificate := (.split 70 (.split 65 (.split 71 (.leaf [4,23,18]) (.split 75 (.leaf [1,7,23,14]) (.leaf [1,23,14,7]))) (.split 71 (.leaf [1,5,23,16]) (.split 67 (.leaf [1,5,23,16]) (.leaf [1,7,23,14])))) (.leaf [1,16,22,1,5]))
private theorem bank94x120Ok : bank94x120.check intervalCaps 17 310089473019397163913164983 19343182157505619484999680 = true := by decide +kernel

private def bank94x118 : Certificate := .split 79 bank94x119 bank94x120
private theorem bank94x118Ok : bank94x118.check intervalCaps 17 309485010109589849325811895 19343182157505619484999680 = true := split_checked (by decide) bank94x119Ok bank94x120Ok

private def bank94x123 : Certificate := (.split 75 (.split 72 (.leaf [22,23]) (.split 76 (.leaf [22,23]) (.leaf [22,23]))) (.split 82 (.leaf [16,20,1,1,7]) (.leaf [22,16,7])))
private theorem bank94x123Ok : bank94x123.check intervalCaps 17 309485305257495028678637751 19344104494709304962580480 = true := by decide +kernel

private def bank94x124 : Certificate := (.split 71 (.split 72 (.split 75 (.leaf [22,23]) (.split 82 (.leaf [22,23]) (.leaf [22,23]))) (.split 76 (.leaf [22,23]) (.leaf [22,23]))) (.split 67 (.leaf [23,22]) (.split 75 (.leaf [22,23]) (.leaf [22,23]))))
private theorem bank94x124Ok : bank94x124.check intervalCaps 17 309485342150983176097740983 19344067601221157543477248 = true := by decide +kernel

private def bank94x122 : Certificate := .split 65 bank94x123 bank94x124
private theorem bank94x122Ok : bank94x122.check intervalCaps 17 309485305257495028678637751 19344067601221157543477248 = true := split_checked (by decide) bank94x123Ok bank94x124Ok

private def bank94x125 : Certificate := (.split 69 (.split 82 (.leaf [16,20,1,1,7]) (.split 75 (.leaf [16,12,1,16]) (.leaf [1,16,22,1,5]))) (.split 82 (.leaf [16,20,1,1,7]) (.split 75 (.leaf [22,23]) (.leaf [22,23]))))
private theorem bank94x125Ok : bank94x125.check intervalCaps 17 309486485849115746089941175 19342887009600440132173824 = true := by decide +kernel

private def bank94x121 : Certificate := .split 70 bank94x122 bank94x125
private theorem bank94x121Ok : bank94x121.check intervalCaps 17 309485305257495028678637751 19342887009600440132173824 = true := split_checked (by decide) bank94x122Ok bank94x125Ok

private def bank94x117 : Certificate := .split 68 bank94x118 bank94x121
private theorem bank94x117Ok : bank94x117.check intervalCaps 17 309485010109589849325811895 19342887009600440132173824 = true := split_checked (by decide) bank94x118Ok bank94x121Ok

private def bank94x128 : Certificate := (.split 70 (.split 65 (.leaf [22,23]) (.split 79 (.split 67 (.leaf [22,23]) (.split 63 (.leaf [22,23]) (.leaf [22,23]))) (.split 71 (.leaf [22,23]) (.split 67 (.leaf [22,23]) (.leaf [22,23]))))) (.split 79 (.split 77 (.leaf [20,7,18]) (.leaf [22,23])) (.leaf [22,23])))
private theorem bank94x128Ok : bank94x128.check intervalCaps 17 328827823223423916121110711 377863214395944953970688 = true := by decide +kernel

private def bank94x129 : Certificate := (.split 80 (.split 79 (.leaf [1,23,4,1,16]) (.split 72 (.split 70 (.leaf [22,23]) (.leaf [22,23])) (.leaf [22,23]))) (.leaf [1,23,4,4,4,1,1,7]))
private theorem bank94x129Ok : bank94x129.check intervalCaps 17 329130054678327573414787255 75631759492287660294144 = true := by decide +kernel

private def bank94x127 : Certificate := .split 78 bank94x128 bank94x129
private theorem bank94x127Ok : bank94x127.check intervalCaps 17 328827823223423916121110711 75631759492287660294144 = true := split_checked (by decide) bank94x128Ok bank94x129Ok

private def bank94x131 : Certificate := (.split 78 (.split 65 (.leaf [22,23]) (.split 79 (.split 67 (.leaf [22,23]) (.split 63 (.leaf [22,23]) (.leaf [22,23]))) (.split 71 (.leaf [22,23]) (.split 67 (.leaf [22,23]) (.leaf [22,23]))))) (.split 77 (.split 72 (.leaf [22,23]) (.split 75 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [22,23])))
private theorem bank94x131Ok : bank94x131.check intervalCaps 17 328903381087149830444529847 1254487387090748178432 = true := by decide +kernel

private def bank94x132 : Certificate := (.split 79 (.leaf [16,18,4,7]) (.leaf [22,23]))
private theorem bank94x132Ok : bank94x132.check intervalCaps 17 328904561678770547855833271 73895766373336875008 = true := by decide +kernel

private def bank94x130 : Certificate := .split 70 bank94x131 bank94x132
private theorem bank94x130Ok : bank94x130.check intervalCaps 17 328903381087149830444529847 73895766373336875008 = true := split_checked (by decide) bank94x131Ok bank94x132Ok

private def bank94x126 : Certificate := .split 76 bank94x127 bank94x130
private theorem bank94x126Ok : bank94x126.check intervalCaps 17 328827823223423916121110711 73895766373336875008 = true := split_checked (by decide) bank94x127Ok bank94x130Ok

private def bank94x116 : Certificate := .split 84 bank94x117 bank94x126
private theorem bank94x116Ok : bank94x116.check intervalCaps 17 309485010109589849325811895 73895766373336875008 = true := split_checked (by decide) bank94x117Ok bank94x126Ok

private def bank94x133 : Certificate := (.split 62 (.leaf [18,22,5]) (.leaf [16,22,7]))
private theorem bank94x133Ok : bank94x133.check intervalCaps 17 309485083896566144164018359 108790078498668544 = true := by decide +kernel

private def bank94x115 : Certificate := .split 66 bank94x116 bank94x133
private theorem bank94x115Ok : bank94x115.check intervalCaps 17 309485010109589849325811895 108790078498668544 = true := split_checked (by decide) bank94x116Ok bank94x133Ok

private def bank94x113 : Certificate := .split 88 bank94x114 bank94x115
private theorem bank94x113Ok : bank94x113.check intervalCaps 17 288244780601030839 108790078498668544 = true := split_checked (by decide) bank94x114Ok bank94x115Ok

private def bank94x135 : Certificate := (.split 84 (.leaf [16,20,1,1,7]) (.split 66 (.split 67 (.split 72 (.leaf [1,1,7,23,4,1,1,7]) (.split 79 (.split 64 (.leaf [22,23]) (.leaf [22,23])) (.leaf [1,1,7,23,4,1,1,7]))) (.split 61 (.leaf [18,18,1,1,7]) (.split 79 (.split 63 (.leaf [22,23]) (.leaf [22,23])) (.leaf [1,1,7,23,4,1,1,7])))) (.leaf [16,20,1,1,7])))
private theorem bank94x135Ok : bank94x135.check intervalCaps 17 360302374638958775 309485009858077553185521664 = true := by decide +kernel

private def bank94x136 : Certificate := (.split 84 (.split 66 (.split 78 (.split 70 (.leaf [22,23]) (.split 79 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [1,1,7,23,4,1,1,7])) (.leaf [16,20,1,1,7])) (.leaf [20,4,1,7,4,1,1,7]))
private theorem bank94x136Ok : bank94x136.check intervalCaps 17 309485010181647443363739831 36732484460740608 = true := by decide +kernel

private def bank94x134 : Certificate := .split 88 bank94x135 bank94x136
private theorem bank94x134Ok : bank94x134.check intervalCaps 17 360302374638958775 36732484460740608 = true := split_checked (by decide) bank94x135Ok bank94x136Ok

private def bank94x112 : Certificate := .split 56 bank94x113 bank94x134
private theorem bank94x112Ok : bank94x112.check intervalCaps 17 288244780601030839 36732484460740608 = true := split_checked (by decide) bank94x113Ok bank94x134Ok

private def bank94x4 : Certificate := .split 58 bank94x5 bank94x112
private theorem bank94x4Ok : bank94x4.check intervalCaps 17 14404449319095 36732484460740608 = true := split_checked (by decide) bank94x5Ok bank94x112Ok

private def bank94x142 : Certificate := (.leaf [23,22])
private theorem bank94x142Ok : bank94x142.check intervalCaps 17 36043201468283063 97206398044606562304 = true := by decide +kernel

private def bank94x144 : Certificate := (.split 68 (.split 69 (.leaf [1,1,23,20]) (.split 61 (.leaf [23,22]) (.split 77 (.leaf [1,1,1,23,4,1,14]) (.leaf [1,1,1,23,4,1,14])))) (.split 71 (.split 69 (.leaf [4,23,18]) (.split 61 (.leaf [23,22]) (.split 73 (.leaf [22,23]) (.leaf [22,23])))) (.leaf [23,22])))
private theorem bank94x144Ok : bank94x144.check intervalCaps 17 4647729219895670967 1273186332743590477824 = true := by decide +kernel

private def bank94x145 : Certificate := (.split 86 (.split 68 (.split 76 (.split 71 (.split 78 (.leaf [22,23]) (.split 82 (.leaf [22,23]) (.leaf [22,23]))) (.split 72 (.split 77 (.leaf [22,23]) (.split 83 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [22,23]))) (.leaf [1,1,23,20])) (.leaf [16,18,4,7])) (.leaf [23,22]))
private theorem bank94x145Ok : bank94x145.check intervalCaps 17 1185239349937306974391 92594712026179174400 = true := by decide +kernel

private def bank94x143 : Certificate := .split 70 bank94x144 bank94x145
private theorem bank94x143Ok : bank94x143.check intervalCaps 17 4647729219895670967 92594712026179174400 = true := split_checked (by decide) bank94x144Ok bank94x145Ok

private def bank94x141 : Certificate := .split 62 bank94x142 bank94x143
private theorem bank94x141Ok : bank94x141.check intervalCaps 17 36043201468283063 92594712026179174400 = true := split_checked (by decide) bank94x142Ok bank94x143Ok

private def bank94x147 : Certificate := (.split 81 (.leaf [16,18,1,1,1,7,1]) (.split 84 (.split 76 (.split 77 (.leaf [16,14,7,7,1]) (.leaf [16,14,1,5,7,1,1])) (.split 69 (.leaf [4,23,18]) (.leaf [4,23,18]))) (.leaf [1,23,20,1])))
private theorem bank94x147Ok : bank94x147.check intervalCaps 17 73823019496306489527 1199399356448752271360 = true := by decide +kernel

private def bank94x148 : Certificate := (.split 74 (.split 68 (.split 84 (.split 61 (.leaf [1,16,22,1,5]) (.leaf [16,22,7])) (.leaf [1,23,20,1])) (.leaf [16,18,1,1,1,7,1])) (.split 72 (.split 68 (.leaf [1,23,20,1]) (.leaf [16,14,7,7,1])) (.leaf [1,23,5,7,4,5])))
private theorem bank94x148Ok : bank94x148.check intervalCaps 17 1254414640213717792951 18807735731340967936 = true := by decide +kernel

private def bank94x146 : Certificate := .split 70 bank94x147 bank94x148
private theorem bank94x146Ok : bank94x146.check intervalCaps 17 73823019496306489527 18807735731340967936 = true := split_checked (by decide) bank94x147Ok bank94x148Ok

private def bank94x140 : Certificate := .split 66 bank94x141 bank94x146
private theorem bank94x140Ok : bank94x140.check intervalCaps 17 36043201468283063 18807735731340967936 = true := split_checked (by decide) bank94x141Ok bank94x146Ok

private def bank94x150 : Certificate := (.split 70 (.split 66 (.split 68 (.split 73 (.split 85 (.leaf [18,22,5]) (.split 71 (.leaf [4,23,18]) (.leaf [1,12,23,4,5]))) (.split 77 (.leaf [1,1,1,23,4,1,14]) (.split 81 (.leaf [1,1,1,23,4,1,14]) (.leaf [1,1,1,23,4,1,14])))) (.leaf [16,18,1,1,1,4,4])) (.leaf [18,22,5])) (.leaf [18,22,5]))
private theorem bank94x150Ok : bank94x150.check intervalCaps 17 18482787275177834679 4972677676058804224 = true := by decide +kernel

private def bank94x151 : Certificate := (.split 68 (.split 63 (.split 70 (.split 69 (.split 89 (.leaf [1,1,1,23,4,1,14]) (.leaf [1,1,23,20])) (.split 73 (.split 89 (.leaf [22,23]) (.leaf [22,23])) (.leaf [16,14,1,14]))) (.leaf [16,22,7])) (.leaf [1,16,22,1,5])) (.leaf [16,18,4,7]))
private theorem bank94x151Ok : bank94x151.check intervalCaps 17 23094473293605222583 360991657631416320 = true := by decide +kernel

private def bank94x149 : Certificate := .split 62 bank94x150 bank94x151
private theorem bank94x149Ok : bank94x149.check intervalCaps 17 18482787275177834679 360991657631416320 = true := split_checked (by decide) bank94x150Ok bank94x151Ok

private def bank94x139 : Certificate := .split 64 bank94x140 bank94x149
private theorem bank94x139Ok : bank94x139.check intervalCaps 17 36043201468283063 360991657631416320 = true := split_checked (by decide) bank94x140Ok bank94x149Ok

private def bank94x154 : Certificate := (.split 86 (.split 68 (.split 66 (.leaf [16,5,5,4,1,14]) (.leaf [16,5,5,4,1,14])) (.split 62 (.leaf [18,4,4,4,1,14]) (.leaf [1,14,7,23]))) (.split 84 (.split 68 (.leaf [1,1,1,23,4,1,14]) (.leaf [1,1,1,23,4,1,14])) (.leaf [1,1,1,23,4,1,7,7])))
private theorem bank94x154Ok : bank94x154.check intervalCaps 17 108100795506210999 309486190701899849729572864 = true := by decide +kernel

private def bank94x155 : Certificate := (.split 66 (.split 86 (.split 68 (.leaf [1,14,23,7]) (.leaf [1,14,23,7])) (.leaf [1,14,23,7])) (.split 61 (.leaf [1,14,23,7]) (.leaf [22,23])))
private theorem bank94x155Ok : bank94x155.check intervalCaps 17 309485009929445864230992055 1180880554781004791808 = true := by decide +kernel

private def bank94x153 : Certificate := .split 88 bank94x154 bank94x155
private theorem bank94x153Ok : bank94x153.check intervalCaps 17 108100795506210999 1180880554781004791808 = true := split_checked (by decide) bank94x154Ok bank94x155Ok

private def bank94x156 : Certificate := (.split 64 (.split 66 (.split 68 (.leaf [1,1,23,4,12,4]) (.leaf [1,1,23,4,12,4])) (.split 74 (.split 72 (.split 77 (.leaf [22,23]) (.leaf [22,23])) (.leaf [1,1,23,4,16])) (.leaf [1,1,23,4,16]))) (.leaf [16,14,1,14]))
private theorem bank94x156Ok : bank94x156.check intervalCaps 17 1180699721512917514423 288934063593488384 = true := by decide +kernel

private def bank94x152 : Certificate := .split 70 bank94x153 bank94x156
private theorem bank94x152Ok : bank94x152.check intervalCaps 17 108100795506210999 288934063593488384 = true := split_checked (by decide) bank94x153Ok bank94x156Ok

private def bank94x138 : Certificate := .split 56 bank94x139 bank94x152
private theorem bank94x138Ok : bank94x138.check intervalCaps 17 36043201468283063 288934063593488384 = true := split_checked (by decide) bank94x139Ok bank94x152Ok

private def bank94x160 : Certificate := (.split 73 (.split 62 (.split 68 (.leaf [1,23,4,1,16]) (.split 88 (.leaf [23,4,18]) (.leaf [23,4,18]))) (.split 69 (.split 68 (.leaf [22,23]) (.split 71 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [23,4,18]))) (.split 68 (.split 62 (.leaf [1,23,5,16]) (.leaf [1,23,5,16])) (.split 62 (.leaf [23,22]) (.leaf [23,4,18]))))
private theorem bank94x160Ok : bank94x160.check intervalCaps 17 324273577619994807 92306481650027462656 = true := by decide +kernel

private def bank94x161 : Certificate := (.split 62 (.split 88 (.leaf [16,18,4,7]) (.leaf [20,7,18])) (.leaf [16,18,4,7]))
private theorem bank94x161Ok : bank94x161.check intervalCaps 17 74111249872458201271 18519505355189256192 = true := by decide +kernel

private def bank94x159 : Certificate := .split 66 bank94x160 bank94x161
private theorem bank94x159Ok : bank94x159.check intervalCaps 17 324273577619994807 18519505355189256192 = true := split_checked (by decide) bank94x160Ok bank94x161Ok

private def bank94x162 : Certificate := (.split 66 (.split 76 (.leaf [1,16,4,1,1,4,18]) (.split 62 (.leaf [18,16,4,7]) (.leaf [1,16,4,1,23]))) (.leaf [1,16,12,16]))
private theorem bank94x162Ok : bank94x162.check intervalCaps 17 18771017651329546423 72761281479704576 = true := by decide +kernel

private def bank94x158 : Certificate := .split 64 bank94x159 bank94x162
private theorem bank94x158Ok : bank94x158.check intervalCaps 17 324273577619994807 72761281479704576 = true := split_checked (by decide) bank94x159Ok bank94x162Ok

private def bank94x163 : Certificate := (.split 88 (.split 84 (.leaf [1,1,7,20,16]) (.leaf [18,4,23])) (.split 66 (.leaf [22,23]) (.leaf [22,23])))
private theorem bank94x163Ok : bank94x163.check intervalCaps 17 396331171657922743 703687441776640 = true := by decide +kernel

private def bank94x157 : Certificate := .split 56 bank94x158 bank94x163
private theorem bank94x157Ok : bank94x157.check intervalCaps 17 324273577619994807 703687441776640 = true := split_checked (by decide) bank94x158Ok bank94x163Ok

private def bank94x137 : Certificate := .split 58 bank94x138 bank94x157
private theorem bank94x137Ok : bank94x137.check intervalCaps 17 36043201468283063 703687441776640 = true := split_checked (by decide) bank94x138Ok bank94x157Ok

private def bank94x3 : Certificate := .split 55 bank94x4 bank94x137
private theorem bank94x3Ok : bank94x3.check intervalCaps 17 14404449319095 703687441776640 = true := split_checked (by decide) bank94x4Ok bank94x137Ok

private def bank94x167 : Certificate := (.split 62 (.leaf [23,22]) (.split 89 (.leaf [1,23,20,1]) (.leaf [23,22])))
private theorem bank94x167Ok : bank94x167.check intervalCaps 17 155141937674423 396879717162024960 = true := by decide +kernel

private def bank94x169 : Certificate := (.split 66 (.leaf [23,22]) (.leaf [1,23,20,1]))
private theorem bank94x169Ok : bank94x169.check intervalCaps 17 36183938956638391 4972536938570448896 = true := by decide +kernel

private def bank94x170 : Certificate := (.split 70 (.split 76 (.split 86 (.split 89 (.leaf [1,1,1,23,4,1,14]) (.leaf [1,1,1,23,4,1,14])) (.leaf [1,1,1,23,4,1,1,1,12])) (.split 66 (.leaf [1,1,23,20]) (.leaf [1,1,1,23,18,1]))) (.split 66 (.split 86 (.split 76 (.leaf [1,23,5,16]) (.leaf [1,1,23,20])) (.leaf [1,23,5,12,4])) (.split 86 (.leaf [1,23,5,16]) (.leaf [1,23,5,16]))))
private theorem bank94x170Ok : bank94x170.check intervalCaps 17 4647869957384026295 360850920143060992 = true := by decide +kernel

private def bank94x168 : Certificate := .split 62 bank94x169 bank94x170
private theorem bank94x168Ok : bank94x168.check intervalCaps 17 36183938956638391 360850920143060992 = true := split_checked (by decide) bank94x169Ok bank94x170Ok

private def bank94x166 : Certificate := .split 55 bank94x167 bank94x168
private theorem bank94x166Ok : bank94x166.check intervalCaps 17 155141937674423 360850920143060992 = true := split_checked (by decide) bank94x167Ok bank94x168Ok

private def bank94x172 : Certificate := (.split 84 (.split 61 (.leaf [1,1,23,20]) (.split 89 (.split 74 (.split 88 (.leaf [1,1,23,12,1,7]) (.split 79 (.split 77 (.leaf [22,23]) (.leaf [22,23])) (.leaf [7,23,7,1,7]))) (.leaf [1,1,23,20])) (.leaf [1,1,23,20]))) (.leaf [1,1,23,20]))
private theorem bank94x172Ok : bank94x172.check intervalCaps 17 72212735975602359 324822123124097024 = true := by decide +kernel

private def bank94x173 : Certificate := (.split 70 (.split 62 (.leaf [1,1,1,23,4,1,7,7]) (.leaf [1,1,1,23,4,1,7,7])) (.split 66 (.leaf [1,1,23,4,12,4]) (.split 74 (.leaf [1,1,23,4,16]) (.leaf [1,1,23,4,16]))))
private theorem bank94x173Ok : bank94x173.check intervalCaps 17 108241532994566327 288793326105133056 = true := by decide +kernel

private def bank94x171 : Certificate := .split 55 bank94x172 bank94x173
private theorem bank94x171Ok : bank94x171.check intervalCaps 17 72212735975602359 288793326105133056 = true := split_checked (by decide) bank94x172Ok bank94x173Ok

private def bank94x165 : Certificate := .split 56 bank94x166 bank94x171
private theorem bank94x165Ok : bank94x165.check intervalCaps 17 155141937674423 288793326105133056 = true := split_checked (by decide) bank94x166Ok bank94x171Ok

private def bank94x175 : Certificate := (.split 56 (.split 62 (.leaf [1,1,23,20]) (.split 66 (.leaf [1,1,23,20]) (.leaf [1,1,1,23,12,7]))) (.split 62 (.split 88 (.leaf [1,1,23,4,1,1,1,4,1,1,7]) (.leaf [1,1,7,23,4,1,1,7])) (.split 66 (.leaf [1,1,23,4,16]) (.leaf [22,23]))))
private theorem bank94x175Ok : bank94x175.check intervalCaps 17 288385518089386167 36591746972385280 = true := by decide +kernel

private def bank94x176 : Certificate := (.split 56 (.split 62 (.split 66 (.leaf [1,1,23,20]) (.leaf [1,1,23,4,16])) (.leaf [1,1,23,4,16])) (.split 88 (.leaf [1,1,23,4,16]) (.leaf [22,23])))
private theorem bank94x176Ok : bank94x176.check intervalCaps 17 324414315108350135 562949953421312 = true := by decide +kernel

private def bank94x174 : Certificate := .split 55 bank94x175 bank94x176
private theorem bank94x174Ok : bank94x174.check intervalCaps 17 288385518089386167 562949953421312 = true := split_checked (by decide) bank94x175Ok bank94x176Ok

private def bank94x164 : Certificate := .split 58 bank94x165 bank94x174
private theorem bank94x164Ok : bank94x164.check intervalCaps 17 155141937674423 562949953421312 = true := split_checked (by decide) bank94x165Ok bank94x174Ok

private def bank94x2 : Certificate := .split 47 bank94x3 bank94x164
private theorem bank94x2Ok : bank94x2.check intervalCaps 17 14404449319095 562949953421312 = true := split_checked (by decide) bank94x3Ok bank94x164Ok

private def bank94x180 : Certificate := (.split 63 (.leaf [23,22]) (.leaf [23,22]))
private theorem bank94x180Ok : bank94x180.check intervalCaps 17 577354402740407 23094458889155903488 = true := by decide +kernel

private def bank94x185 : Certificate := (.split 85 (.split 81 (.split 61 (.leaf [22,23]) (.split 70 (.leaf [22,23]) (.split 88 (.leaf [22,23]) (.leaf [22,23])))) (.split 80 (.split 73 (.leaf [22,23]) (.split 65 (.leaf [22,23]) (.leaf [22,23]))) (.split 79 (.leaf [12,23,4,1,5]) (.leaf [22,23])))) (.split 73 (.leaf [1,1,1,7,23,12]) (.leaf [23,22])))
private theorem bank94x185Ok : bank94x185.check intervalCaps 17 4612263372830128311 77597944529427618368323584 = true := by decide +kernel

private def bank94x186 : Certificate := (.split 83 (.split 82 (.split 74 (.leaf [1,1,1,7,23,4,1,7]) (.split 78 (.split 70 (.leaf [22,23]) (.leaf [22,23])) (.leaf [22,23]))) (.split 79 (.split 78 (.split 70 (.leaf [22,23]) (.leaf [22,23])) (.split 70 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [16,22,7]))) (.leaf [1,1,23,20]))
private theorem bank94x186Ok : bank94x186.check intervalCaps 17 75562475989287153547447 77522386665701704044904448 = true := by decide +kernel

private def bank94x184 : Certificate := .split 76 bank94x185 bank94x186
private theorem bank94x184Ok : bank94x184.check intervalCaps 17 4612263372830128311 77522386665701704044904448 = true := split_checked (by decide) bank94x185Ok bank94x186Ok

private def bank94x188 : Certificate := (.split 85 (.split 81 (.split 61 (.leaf [22,23]) (.split 70 (.leaf [22,23]) (.split 88 (.leaf [22,23]) (.leaf [22,23])))) (.split 80 (.split 73 (.leaf [22,23]) (.split 65 (.leaf [22,23]) (.leaf [22,23]))) (.split 79 (.leaf [12,23,4,1,5]) (.leaf [22,23])))) (.split 73 (.leaf [1,1,1,7,23,12]) (.leaf [23,22])))
private theorem bank94x188Ok : bank94x188.check intervalCaps 17 4612404110318483639 77597944529286880879968256 = true := by decide +kernel

private def bank94x189 : Certificate := (.split 83 (.split 82 (.split 74 (.leaf [1,1,1,7,23,4,1,7]) (.split 78 (.split 70 (.leaf [22,23]) (.leaf [22,23])) (.leaf [22,23]))) (.split 79 (.split 78 (.split 70 (.leaf [22,23]) (.leaf [22,23])) (.split 70 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [1,23,14,7]))) (.leaf [1,1,23,20]))
private theorem bank94x189Ok : bank94x189.check intervalCaps 17 75562476130024641902775 77522386665560966556549120 = true := by decide +kernel

private def bank94x187 : Certificate := .split 76 bank94x188 bank94x189
private theorem bank94x187Ok : bank94x187.check intervalCaps 17 4612404110318483639 77522386665560966556549120 = true := split_checked (by decide) bank94x188Ok bank94x189Ok

private def bank94x183 : Certificate := .split 47 bank94x184 bank94x187
private theorem bank94x183Ok : bank94x183.check intervalCaps 17 4612263372830128311 77522386665560966556549120 = true := split_checked (by decide) bank94x184Ok bank94x187Ok

private def bank94x190 : Certificate := (.split 78 (.split 47 (.leaf [23,22]) (.leaf [23,22])) (.leaf [4,23,18]))
private theorem bank94x190Ok : bank94x190.check intervalCaps 17 77371257067599640011323575 151134210224699375353856 = true := by decide +kernel

private def bank94x182 : Certificate := .split 86 bank94x183 bank94x190
private theorem bank94x182Ok : bank94x182.check intervalCaps 17 4612263372830128311 151134210224699375353856 = true := split_checked (by decide) bank94x183Ok bank94x190Ok

private def bank94x191 : Certificate := (.leaf [23,22])
private theorem bank94x191Ok : bank94x191.check intervalCaps 17 151120339715201476966583 18482772870728515584 = true := by decide +kernel

private def bank94x181 : Certificate := .split 77 bank94x182 bank94x191
private theorem bank94x181Ok : bank94x181.check intervalCaps 17 4612263372830128311 18482772870728515584 = true := split_checked (by decide) bank94x182Ok bank94x191Ok

private def bank94x179 : Certificate := .split 62 bank94x180 bank94x181
private theorem bank94x179Ok : bank94x179.check intervalCaps 17 577354402740407 18482772870728515584 = true := split_checked (by decide) bank94x180Ok bank94x181Ok

private def bank94x196 : Certificate := (.split 85 (.leaf [18,22,5]) (.split 73 (.split 83 (.split 75 (.leaf [22,23]) (.split 70 (.leaf [22,23]) (.leaf [22,23]))) (.split 87 (.leaf [18,22,5]) (.leaf [14,23,4,4]))) (.leaf [23,22])))
private theorem bank94x196Ok : bank94x196.check intervalCaps 17 18447321428112292023 831141148699873003962368 = true := by decide +kernel

private def bank94x197 : Certificate := (.split 74 (.split 81 (.split 75 (.leaf [1,1,1,7,23,12]) (.split 83 (.split 80 (.leaf [22,23]) (.split 70 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [18,22,5]))) (.split 80 (.split 83 (.split 75 (.leaf [22,23]) (.split 78 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [18,22,5])) (.leaf [4,7,23,7,4]))) (.leaf [1,1,23,20]))
private theorem bank94x197Ok : bank94x197.check intervalCaps 17 604481357128742699645111 226678238892558416609280 = true := by decide +kernel

private def bank94x195 : Certificate := .split 79 bank94x196 bank94x197
private theorem bank94x195Ok : bank94x195.check intervalCaps 17 18447321428112292023 226678238892558416609280 = true := split_checked (by decide) bank94x196Ok bank94x197Ok

private def bank94x200 : Certificate := (.split 73 (.split 80 (.split 81 (.leaf [22,23]) (.split 75 (.leaf [22,23]) (.split 78 (.leaf [22,23]) (.leaf [22,23])))) (.split 72 (.leaf [1,5,23,16]) (.leaf [7,23,7,1,7]))) (.split 61 (.leaf [23,22]) (.leaf [18,22,5])))
private theorem bank94x200Ok : bank94x200.check intervalCaps 17 75576311047342435711159 5005713119556639372869632 = true := by decide +kernel

private def bank94x201 : Certificate := (.split 72 (.split 79 (.split 73 (.leaf [1,5,23,16]) (.split 61 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [1,1,23,20])) (.leaf [4,23,18]))
private theorem bank94x201Ok : bank94x201.check intervalCaps 17 94465776978821016565943 4986823653625160792014848 = true := by decide +kernel

private def bank94x199 : Certificate := .split 74 bank94x200 bank94x201
private theorem bank94x199Ok : bank94x199.check intervalCaps 17 75576311047342435711159 4986823653625160792014848 = true := split_checked (by decide) bank94x200Ok bank94x201Ok

private def bank94x202 : Certificate := (.leaf [4,23,18])
private theorem bank94x202Ok : bank94x202.check intervalCaps 17 4911279589505859134535863 151120375166644093190144 = true := by decide +kernel

private def bank94x198 : Certificate := .split 82 bank94x199 bank94x202
private theorem bank94x198Ok : bank94x198.check intervalCaps 17 75576311047342435711159 151120375166644093190144 = true := split_checked (by decide) bank94x199Ok bank94x202Ok

private def bank94x194 : Certificate := .split 76 bank94x195 bank94x198
private theorem bank94x194Ok : bank94x194.check intervalCaps 17 18447321428112292023 151120375166644093190144 = true := split_checked (by decide) bank94x195Ok bank94x198Ok

private def bank94x203 : Certificate := (.leaf [23,22])
private theorem bank94x203Ok : bank94x203.check intervalCaps 17 151134174773256759130295 4647714815446351872 = true := by decide +kernel

private def bank94x193 : Certificate := .split 77 bank94x194 bank94x203
private theorem bank94x193Ok : bank94x193.check intervalCaps 17 18447321428112292023 4647714815446351872 = true := split_checked (by decide) bank94x194Ok bank94x203Ok

private def bank94x204 : Certificate := (.split 63 (.split 76 (.split 85 (.leaf [16,22,7]) (.split 73 (.leaf [1,1,7,23,7,1,5]) (.leaf [23,22]))) (.split 82 (.split 69 (.leaf [1,1,23,20]) (.leaf [16,22,7])) (.leaf [4,23,18]))) (.leaf [23,22]))
private theorem bank94x204Ok : bank94x204.check intervalCaps 17 23059007446539679927 36028797018963968 = true := by decide +kernel

private def bank94x192 : Certificate := .split 62 bank94x193 bank94x204
private theorem bank94x192Ok : bank94x192.check intervalCaps 17 18447321428112292023 36028797018963968 = true := split_checked (by decide) bank94x193Ok bank94x204Ok

private def bank94x178 : Certificate := .split 64 bank94x179 bank94x192
private theorem bank94x178Ok : bank94x178.check intervalCaps 17 577354402740407 36028797018963968 = true := split_checked (by decide) bank94x179Ok bank94x192Ok

private def bank94x206 : Certificate := (.split 63 (.split 62 (.leaf [23,22]) (.split 70 (.leaf [4,23,18]) (.split 76 (.split 78 (.leaf [18,23,4]) (.split 77 (.leaf [22,23]) (.leaf [22,23]))) (.leaf [1,1,23,20])))) (.split 62 (.leaf [23,22]) (.split 70 (.leaf [4,23,18]) (.split 76 (.leaf [18,23,4]) (.leaf [1,1,23,20])))))
private theorem bank94x206Ok : bank94x206.check intervalCaps 17 36606151421704375 18446744073709551616 = true := by decide +kernel

private def bank94x207 : Certificate := (.split 62 (.split 82 (.split 77 (.split 85 (.leaf [22,23]) (.leaf [22,23])) (.leaf [23,22])) (.split 70 (.leaf [4,23,18]) (.leaf [1,12,23,4,5]))) (.split 63 (.split 76 (.split 73 (.leaf [22,23]) (.leaf [22,23])) (.leaf [1,1,23,20])) (.split 76 (.leaf [22,23]) (.leaf [22,23]))))
private theorem bank94x207Ok : bank94x207.check intervalCaps 17 18483350225131255991 0 = true := by decide +kernel

private def bank94x205 : Certificate := .split 64 bank94x206 bank94x207
private theorem bank94x205Ok : bank94x205.check intervalCaps 17 36606151421704375 0 = true := split_checked (by decide) bank94x206Ok bank94x207Ok

private def bank94x177 : Certificate := .split 55 bank94x178 bank94x205
private theorem bank94x177Ok : bank94x177.check intervalCaps 17 577354402740407 0 = true := split_checked (by decide) bank94x178Ok bank94x205Ok

private def bank94x1 : Certificate := .split 49 bank94x2 bank94x177
private theorem bank94x1Ok : bank94x1.check intervalCaps 17 14404449319095 0 = true := split_checked (by decide) bank94x2Ok bank94x177Ok

theorem safe94 : Safe 14404449319095 17 := fun free fixed => result free fixed bank94x1 bank94x1Ok

def rows0033 : List (Nat × Nat) := [(14404449319095,17)]
theorem verified0033 : Accurate rows0033 := (cons safe94 empty)
#print axioms verified0033
end Erdos142Interval90.PhysicalDecision.Checked
