import W51SparseFourPage000
import W51SparseFourPage001
import W51SparseFourPage002
import W51SparseFourPage003
import W51SparseFourPage004
import W51SparseFourPage005
import W51SparseFourPage006
import W51SparseFourPage007
import W51SparseFourPage008
import W51SparseFourPage009
import W51SparseFourPage010
import W51SparseFourPage011
import W51SparseFourPage012
import W51SparseFourPage013
import W51SparseFourPage014
import W51SparseFourPage015
import W51SparseFourPage016
import W51SparseFourPage017
import W51SparseFourPage018
import W51SparseFourPage019
import W51SparseFourPage020
import W51SparseFourPage021
import W51SparseFourPage022
import W51SparseFourPage023
import W51SparseFourPage024
import W51SparseFourPage025
import W51SparseFourPage026
import W51SparseFourPage027
import W51SparseFourPage028
import W51SparseFourPage029
import W51SparseFourPage030
import W51SparseFourPage031
import W51SparseFourPage032
import W51SparseFourPage033
import W51SparseFourPage034
import W51SparseFourPage035
import W51SparseFourPage036
import W51SparseFourPage037
import W51SparseFourPage038
import W51SparseFourPage039
import W51SparseFourPage040
import W51SparseFourPage041
import W51SparseFourPage042
import W51SparseFourPage043
import W51SparseFourPage044
import W51SparseFourPage045
import W51SparseFourPage046
import W51SparseFourPage047
import W51SparseFourPage048
import W51SparseFourPage049
import W51SparseFourPage050
import W51SparseFourPage051
import W51SparseFourPage052
import W51SparseFourPage053
import W51SparseFourPage054
import W51SparseFourPage055
import W51SparseFourPage056
import W51SparseFourPage057
import W51SparseFourPage058
import W51SparseFourPage059
import W51SparseFourPage060
import W51SparseFourPage061
import W51SparseFourPage062
import W51SparseFourPage063
import W51SparseFourPage064
import W51SparseFourPage065
import W51SparseFourPage066
import W51SparseFourPage067
import W51SparseFourPage068
import W51SparseFourPage069
import W51SparseFourPage070
import W51SparseFourPage071
import W51SparseFourPage072
import W51SparseFourPage073
import W51SparseFourPage074
import W51SparseFourPage075
import W51SparseFourPage076
import W51SparseFourPage077
import W51SparseFourPage078
import W51SparseFourPage079
import W51SparseFourPage080
import W51SparseFourPage081
import W51SparseFourPage082
import W51SparseFourPage083
import W51SparseFourPage084

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0006 : band (roots 4 77) 1 15=true := join_bands (roots 4 77) 1 7 8 cert0004 cert0005

theorem cert0009 : band (roots 5 103) 1 4=true := join_bands (roots 5 103) 1 3 1 cert0007 cert0008

theorem cert0011 : band (roots 5 103) 1 8=true := join_bands (roots 5 103) 1 4 4 cert0009 cert0010

theorem cert0014 : band (roots 5 103) 9 8=true := join_bands (roots 5 103) 9 7 1 cert0012 cert0013

theorem cert0016 : band (roots 5 103) 9 23=true := join_bands (roots 5 103) 9 8 15 cert0014 cert0015

theorem cert0017 : band (roots 5 103) 1 31=true := join_bands (roots 5 103) 1 8 23 cert0011 cert0016

theorem cert0021 : band (children 6 2 128 3 0 0) 0 2=true := join_bands (children 6 2 128 3 0 0) 0 1 1 cert0019 cert0020

theorem cert0022 : W51.ForcedSparseSeed.check 6 2 128 4 0 0=true := grow 6 2 128 3 0 0 1 (by decide +kernel) cert0021

theorem cert0023 : band (roots 6 128) 2 1=true := single (roots 6 128) 2 cert0022

theorem cert0024 : band (roots 6 128) 1 2=true := join_bands (roots 6 128) 1 1 1 cert0018 cert0023

theorem cert0026 : band (roots 6 128) 1 4=true := join_bands (roots 6 128) 1 2 2 cert0024 cert0025

theorem cert0030 : band (children 6 8 128 3 0 0) 0 4=true := join_bands (children 6 8 128 3 0 0) 0 1 3 cert0028 cert0029

theorem cert0031 : W51.ForcedSparseSeed.check 6 8 128 4 0 0=true := grow 6 8 128 3 0 0 3 (by decide +kernel) cert0030

theorem cert0032 : band (roots 6 128) 8 1=true := single (roots 6 128) 8 cert0031

theorem cert0033 : band (roots 6 128) 5 4=true := join_bands (roots 6 128) 5 3 1 cert0027 cert0032

theorem cert0034 : band (roots 6 128) 1 8=true := join_bands (roots 6 128) 1 4 4 cert0026 cert0033

theorem cert0038 : band (children 6 16 128 3 0 0) 0 5=true := join_bands (children 6 16 128 3 0 0) 0 3 2 cert0036 cert0037

theorem cert0039 : W51.ForcedSparseSeed.check 6 16 128 4 0 0=true := grow 6 16 128 3 0 0 4 (by decide +kernel) cert0038

theorem cert0040 : band (roots 6 128) 16 1=true := single (roots 6 128) 16 cert0039

theorem cert0041 : band (roots 6 128) 9 8=true := join_bands (roots 6 128) 9 7 1 cert0035 cert0040

theorem cert0042 : band (roots 6 128) 1 16=true := join_bands (roots 6 128) 1 8 8 cert0034 cert0041

theorem cert0046 : band (children 6 32 128 3 0 0) 0 6=true := join_bands (children 6 32 128 3 0 0) 0 3 3 cert0044 cert0045

theorem cert0047 : W51.ForcedSparseSeed.check 6 32 128 4 0 0=true := grow 6 32 128 3 0 0 5 (by decide +kernel) cert0046

theorem cert0048 : band (roots 6 128) 32 1=true := single (roots 6 128) 32 cert0047

theorem cert0049 : band (roots 6 128) 17 16=true := join_bands (roots 6 128) 17 15 1 cert0043 cert0048

theorem cert0052 : band (roots 6 128) 33 31=true := join_bands (roots 6 128) 33 16 15 cert0050 cert0051

theorem cert0053 : band (roots 6 128) 17 47=true := join_bands (roots 6 128) 17 16 31 cert0049 cert0052

theorem cert0054 : band (roots 6 128) 1 63=true := join_bands (roots 6 128) 1 16 47 cert0042 cert0053

theorem cert0058 : band (children 7 2 157 3 0 0) 0 2=true := join_bands (children 7 2 157 3 0 0) 0 1 1 cert0056 cert0057

theorem cert0059 : W51.ForcedSparseSeed.check 7 2 157 4 0 0=true := grow 7 2 157 3 0 0 1 (by decide +kernel) cert0058

theorem cert0060 : band (roots 7 157) 2 1=true := single (roots 7 157) 2 cert0059

theorem cert0061 : band (roots 7 157) 1 2=true := join_bands (roots 7 157) 1 1 1 cert0055 cert0060

theorem cert0063 : band (roots 7 157) 1 3=true := join_bands (roots 7 157) 1 2 1 cert0061 cert0062

theorem cert0067 : band (children 7 4 157 2 4 3) 0 21=true := join_bands (children 7 4 157 2 4 3) 0 12 9 cert0065 cert0066

theorem cert0068 : W51.ForcedSparseSeed.check 7 4 157 3 4 3=true := grow 7 4 157 2 4 3 23 (by decide +kernel) cert0067

theorem cert0069 : band (children 7 4 157 3 0 0) 2 1=true := single (children 7 4 157 3 0 0) 2 cert0068

theorem cert0070 : band (children 7 4 157 3 0 0) 0 3=true := join_bands (children 7 4 157 3 0 0) 0 2 1 cert0064 cert0069

theorem cert0071 : W51.ForcedSparseSeed.check 7 4 157 4 0 0=true := grow 7 4 157 3 0 0 2 (by decide +kernel) cert0070

theorem cert0072 : band (roots 7 157) 4 1=true := single (roots 7 157) 4 cert0071

theorem cert0073 : band (roots 7 157) 1 4=true := join_bands (roots 7 157) 1 3 1 cert0063 cert0072

theorem cert0077 : band (children 7 8 157 3 0 0) 0 3=true := join_bands (children 7 8 157 3 0 0) 0 2 1 cert0075 cert0076

theorem cert0080 : band (children 7 8 157 2 8 4) 0 14=true := join_bands (children 7 8 157 2 8 4) 0 9 5 cert0078 cert0079

theorem cert0081 : W51.ForcedSparseSeed.check 7 8 157 3 8 4=true := grow 7 8 157 2 8 4 17 (by decide +kernel) cert0080

theorem cert0082 : band (children 7 8 157 3 0 0) 3 1=true := single (children 7 8 157 3 0 0) 3 cert0081

theorem cert0083 : band (children 7 8 157 3 0 0) 0 4=true := join_bands (children 7 8 157 3 0 0) 0 3 1 cert0077 cert0082

theorem cert0084 : W51.ForcedSparseSeed.check 7 8 157 4 0 0=true := grow 7 8 157 3 0 0 3 (by decide +kernel) cert0083

theorem cert0085 : band (roots 7 157) 8 1=true := single (roots 7 157) 8 cert0084

theorem cert0086 : band (roots 7 157) 5 4=true := join_bands (roots 7 157) 5 3 1 cert0074 cert0085

theorem cert0087 : band (roots 7 157) 1 8=true := join_bands (roots 7 157) 1 4 4 cert0073 cert0086

theorem cert0091 : band (children 7 16 157 2 1 1) 0 16=true := join_bands (children 7 16 157 2 1 1) 0 14 2 cert0089 cert0090

theorem cert0093 : band (children 7 16 157 2 1 1) 0 25=true := join_bands (children 7 16 157 2 1 1) 0 16 9 cert0091 cert0092

theorem cert0094 : W51.ForcedSparseSeed.check 7 16 157 3 1 1=true := grow 7 16 157 2 1 1 25 (by decide +kernel) cert0093

theorem cert0095 : band (children 7 16 157 3 0 0) 0 1=true := single (children 7 16 157 3 0 0) 0 cert0094

theorem cert0097 : band (children 7 16 157 3 0 0) 0 5=true := join_bands (children 7 16 157 3 0 0) 0 1 4 cert0095 cert0096

theorem cert0098 : W51.ForcedSparseSeed.check 7 16 157 4 0 0=true := grow 7 16 157 3 0 0 4 (by decide +kernel) cert0097

theorem cert0099 : band (roots 7 157) 16 1=true := single (roots 7 157) 16 cert0098

theorem cert0100 : band (roots 7 157) 9 8=true := join_bands (roots 7 157) 9 7 1 cert0088 cert0099

theorem cert0104 : band (children 7 24 157 3 0 0) 0 18=true := join_bands (children 7 24 157 3 0 0) 0 13 5 cert0102 cert0103

theorem cert0105 : W51.ForcedSparseSeed.check 7 24 157 4 0 0=true := grow 7 24 157 3 0 0 17 (by decide +kernel) cert0104

theorem cert0106 : band (roots 7 157) 24 1=true := single (roots 7 157) 24 cert0105

theorem cert0107 : band (roots 7 157) 17 8=true := join_bands (roots 7 157) 17 7 1 cert0101 cert0106

theorem cert0109 : band (roots 7 157) 17 12=true := join_bands (roots 7 157) 17 8 4 cert0107 cert0108

theorem cert0110 : band (roots 7 157) 9 20=true := join_bands (roots 7 157) 9 8 12 cert0100 cert0109

theorem cert0111 : band (roots 7 157) 1 28=true := join_bands (roots 7 157) 1 8 20 cert0087 cert0110

theorem cert0115 : band (children 7 32 157 3 0 0) 0 5=true := join_bands (children 7 32 157 3 0 0) 0 3 2 cert0113 cert0114

theorem cert0117 : band (children 7 32 157 3 0 0) 0 6=true := join_bands (children 7 32 157 3 0 0) 0 5 1 cert0115 cert0116

theorem cert0118 : W51.ForcedSparseSeed.check 7 32 157 4 0 0=true := grow 7 32 157 3 0 0 5 (by decide +kernel) cert0117

theorem cert0119 : band (roots 7 157) 32 1=true := single (roots 7 157) 32 cert0118

theorem cert0120 : band (roots 7 157) 29 4=true := join_bands (roots 7 157) 29 3 1 cert0112 cert0119

theorem cert0122 : band (roots 7 157) 29 5=true := join_bands (roots 7 157) 29 4 1 cert0120 cert0121

theorem cert0126 : band (children 7 48 157 3 0 0) 0 19=true := join_bands (children 7 48 157 3 0 0) 0 7 12 cert0124 cert0125

theorem cert0127 : W51.ForcedSparseSeed.check 7 48 157 4 0 0=true := grow 7 48 157 3 0 0 18 (by decide +kernel) cert0126

theorem cert0128 : band (roots 7 157) 48 1=true := single (roots 7 157) 48 cert0127

theorem cert0129 : band (roots 7 157) 34 15=true := join_bands (roots 7 157) 34 14 1 cert0123 cert0128

theorem cert0131 : band (roots 7 157) 34 30=true := join_bands (roots 7 157) 34 15 15 cert0129 cert0130

theorem cert0132 : band (roots 7 157) 29 35=true := join_bands (roots 7 157) 29 5 30 cert0122 cert0131

theorem cert0136 : band (children 7 64 157 2 2 2) 0 23=true := join_bands (children 7 64 157 2 2 2) 0 16 7 cert0134 cert0135

theorem cert0139 : band (children 7 64 157 2 2 2) 23 10=true := join_bands (children 7 64 157 2 2 2) 23 4 6 cert0137 cert0138

theorem cert0140 : band (children 7 64 157 2 2 2) 0 33=true := join_bands (children 7 64 157 2 2 2) 0 23 10 cert0136 cert0139

theorem cert0141 : W51.ForcedSparseSeed.check 7 64 157 3 2 2=true := grow 7 64 157 2 2 2 34 (by decide +kernel) cert0140

theorem cert0142 : band (children 7 64 157 3 0 0) 1 1=true := single (children 7 64 157 3 0 0) 1 cert0141

theorem cert0143 : band (children 7 64 157 3 0 0) 0 2=true := join_bands (children 7 64 157 3 0 0) 0 1 1 cert0133 cert0142

theorem cert0146 : band (children 7 64 157 3 0 0) 2 4=true := join_bands (children 7 64 157 3 0 0) 2 1 3 cert0144 cert0145

theorem cert0148 : band (children 7 64 157 3 0 0) 2 5=true := join_bands (children 7 64 157 3 0 0) 2 4 1 cert0146 cert0147

theorem cert0149 : band (children 7 64 157 3 0 0) 0 7=true := join_bands (children 7 64 157 3 0 0) 0 2 5 cert0143 cert0148

theorem cert0150 : W51.ForcedSparseSeed.check 7 64 157 4 0 0=true := grow 7 64 157 3 0 0 6 (by decide +kernel) cert0149

theorem cert0151 : band (roots 7 157) 64 1=true := single (roots 7 157) 64 cert0150

theorem cert0152 : band (roots 7 157) 29 36=true := join_bands (roots 7 157) 29 35 1 cert0132 cert0151

theorem cert0155 : band (roots 7 157) 65 31=true := join_bands (roots 7 157) 65 8 23 cert0153 cert0154

theorem cert0158 : band (children 7 96 157 3 0 0) 0 20=true := join_bands (children 7 96 157 3 0 0) 0 11 9 cert0156 cert0157

theorem cert0159 : W51.ForcedSparseSeed.check 7 96 157 4 0 0=true := grow 7 96 157 3 0 0 19 (by decide +kernel) cert0158

theorem cert0160 : band (roots 7 157) 96 1=true := single (roots 7 157) 96 cert0159

theorem cert0161 : band (roots 7 157) 65 32=true := join_bands (roots 7 157) 65 31 1 cert0155 cert0160

theorem cert0163 : band (roots 7 157) 65 63=true := join_bands (roots 7 157) 65 32 31 cert0161 cert0162

theorem cert0164 : band (roots 7 157) 29 99=true := join_bands (roots 7 157) 29 36 63 cert0152 cert0163

theorem cert0165 : band (roots 7 157) 1 127=true := join_bands (roots 7 157) 1 28 99 cert0111 cert0164

theorem cert0168 : band (children 8 1 196 2 1 1) 0 11=true := join_bands (children 8 1 196 2 1 1) 0 9 2 cert0166 cert0167

theorem cert0170 : band (children 8 1 196 2 1 1) 0 16=true := join_bands (children 8 1 196 2 1 1) 0 11 5 cert0168 cert0169

theorem cert0171 : W51.ForcedSparseSeed.check 8 1 196 3 1 1=true := grow 8 1 196 2 1 1 16 (by decide +kernel) cert0170

theorem cert0172 : band (children 8 1 196 3 0 0) 0 1=true := single (children 8 1 196 3 0 0) 0 cert0171

theorem cert0173 : W51.ForcedSparseSeed.check 8 1 196 4 0 0=true := grow 8 1 196 3 0 0 0 (by decide +kernel) cert0172

theorem cert0174 : band (roots 8 196) 1 1=true := single (roots 8 196) 1 cert0173

theorem cert0177 : band (children 8 2 196 2 1 1) 0 17=true := join_bands (children 8 2 196 2 1 1) 0 11 6 cert0175 cert0176

theorem cert0178 : W51.ForcedSparseSeed.check 8 2 196 3 1 1=true := grow 8 2 196 2 1 1 17 (by decide +kernel) cert0177

theorem cert0179 : band (children 8 2 196 3 0 0) 0 1=true := single (children 8 2 196 3 0 0) 0 cert0178

theorem cert0181 : band (children 8 2 196 3 0 0) 0 2=true := join_bands (children 8 2 196 3 0 0) 0 1 1 cert0179 cert0180

theorem cert0182 : W51.ForcedSparseSeed.check 8 2 196 4 0 0=true := grow 8 2 196 3 0 0 1 (by decide +kernel) cert0181

theorem cert0183 : band (roots 8 196) 2 1=true := single (roots 8 196) 2 cert0182

theorem cert0184 : band (roots 8 196) 1 2=true := join_bands (roots 8 196) 1 1 1 cert0174 cert0183

theorem cert0189 : band (children 8 4 196 2 4 3) 0 8=true := join_bands (children 8 4 196 2 4 3) 0 2 6 cert0187 cert0188

theorem cert0190 : W51.ForcedSparseSeed.check 8 4 196 3 4 3=true := grow 8 4 196 2 4 3 10 (by decide +kernel) cert0189

theorem cert0191 : band (children 8 4 196 3 0 0) 2 1=true := single (children 8 4 196 3 0 0) 2 cert0190

theorem cert0192 : band (children 8 4 196 3 0 0) 0 3=true := join_bands (children 8 4 196 3 0 0) 0 2 1 cert0186 cert0191

theorem cert0193 : W51.ForcedSparseSeed.check 8 4 196 4 0 0=true := grow 8 4 196 3 0 0 2 (by decide +kernel) cert0192

theorem cert0194 : band (roots 8 196) 4 1=true := single (roots 8 196) 4 cert0193

theorem cert0195 : band (roots 8 196) 3 2=true := join_bands (roots 8 196) 3 1 1 cert0185 cert0194

theorem cert0199 : band (children 8 6 196 3 0 0) 0 11=true := join_bands (children 8 6 196 3 0 0) 0 6 5 cert0197 cert0198

theorem cert0200 : W51.ForcedSparseSeed.check 8 6 196 4 0 0=true := grow 8 6 196 3 0 0 10 (by decide +kernel) cert0199

theorem cert0201 : band (roots 8 196) 6 1=true := single (roots 8 196) 6 cert0200

theorem cert0202 : band (roots 8 196) 5 2=true := join_bands (roots 8 196) 5 1 1 cert0196 cert0201

theorem cert0203 : band (roots 8 196) 3 4=true := join_bands (roots 8 196) 3 2 2 cert0195 cert0202

theorem cert0204 : band (roots 8 196) 1 6=true := join_bands (roots 8 196) 1 2 4 cert0184 cert0203

theorem cert0208 : band (children 8 8 196 2 1 1) 0 19=true := join_bands (children 8 8 196 2 1 1) 0 14 5 cert0206 cert0207

theorem cert0209 : W51.ForcedSparseSeed.check 8 8 196 3 1 1=true := grow 8 8 196 2 1 1 19 (by decide +kernel) cert0208

theorem cert0210 : band (children 8 8 196 3 0 0) 0 1=true := single (children 8 8 196 3 0 0) 0 cert0209

theorem cert0213 : band (children 8 8 196 3 0 0) 1 2=true := join_bands (children 8 8 196 3 0 0) 1 1 1 cert0211 cert0212

theorem cert0214 : band (children 8 8 196 3 0 0) 0 3=true := join_bands (children 8 8 196 3 0 0) 0 1 2 cert0210 cert0213

theorem cert0217 : band (children 8 8 196 2 8 4) 0 15=true := join_bands (children 8 8 196 2 8 4) 0 10 5 cert0215 cert0216

theorem cert0219 : band (children 8 8 196 2 8 4) 0 21=true := join_bands (children 8 8 196 2 8 4) 0 15 6 cert0217 cert0218

theorem cert0222 : band (children 8 8 196 2 8 4) 21 11=true := join_bands (children 8 8 196 2 8 4) 21 6 5 cert0220 cert0221

theorem cert0223 : band (children 8 8 196 2 8 4) 0 32=true := join_bands (children 8 8 196 2 8 4) 0 21 11 cert0219 cert0222

theorem cert0224 : W51.ForcedSparseSeed.check 8 8 196 3 8 4=true := grow 8 8 196 2 8 4 35 (by decide +kernel) cert0223

theorem cert0225 : band (children 8 8 196 3 0 0) 3 1=true := single (children 8 8 196 3 0 0) 3 cert0224

theorem cert0226 : band (children 8 8 196 3 0 0) 0 4=true := join_bands (children 8 8 196 3 0 0) 0 3 1 cert0214 cert0225

theorem cert0227 : W51.ForcedSparseSeed.check 8 8 196 4 0 0=true := grow 8 8 196 3 0 0 3 (by decide +kernel) cert0226

theorem cert0228 : band (roots 8 196) 8 1=true := single (roots 8 196) 8 cert0227

theorem cert0229 : band (roots 8 196) 7 2=true := join_bands (roots 8 196) 7 1 1 cert0205 cert0228

theorem cert0230 : band (roots 8 196) 1 8=true := join_bands (roots 8 196) 1 6 2 cert0204 cert0229

theorem cert0234 : band (children 8 12 196 3 0 0) 0 7=true := join_bands (children 8 12 196 3 0 0) 0 2 5 cert0232 cert0233

theorem cert0237 : band (children 8 12 196 3 0 0) 7 5=true := join_bands (children 8 12 196 3 0 0) 7 4 1 cert0235 cert0236

theorem cert0238 : band (children 8 12 196 3 0 0) 0 12=true := join_bands (children 8 12 196 3 0 0) 0 7 5 cert0234 cert0237

theorem cert0239 : W51.ForcedSparseSeed.check 8 12 196 4 0 0=true := grow 8 12 196 3 0 0 11 (by decide +kernel) cert0238

theorem cert0240 : band (roots 8 196) 12 1=true := single (roots 8 196) 12 cert0239

theorem cert0241 : band (roots 8 196) 9 4=true := join_bands (roots 8 196) 9 3 1 cert0231 cert0240

theorem cert0243 : band (roots 8 196) 9 7=true := join_bands (roots 8 196) 9 4 3 cert0241 cert0242

theorem cert0246 : band (children 8 16 196 2 1 1) 0 12=true := join_bands (children 8 16 196 2 1 1) 0 9 3 cert0244 cert0245

theorem cert0247 : W51.ForcedSparseSeed.check 8 16 196 3 1 1=true := grow 8 16 196 2 1 1 12 (by decide +kernel) cert0246

theorem cert0248 : band (children 8 16 196 3 0 0) 0 1=true := single (children 8 16 196 3 0 0) 0 cert0247

theorem cert0251 : band (children 8 16 196 2 2 2) 0 8=true := join_bands (children 8 16 196 2 2 2) 0 7 1 cert0249 cert0250

theorem cert0253 : band (children 8 16 196 2 2 2) 0 11=true := join_bands (children 8 16 196 2 2 2) 0 8 3 cert0251 cert0252

theorem cert0254 : W51.ForcedSparseSeed.check 8 16 196 3 2 2=true := grow 8 16 196 2 2 2 12 (by decide +kernel) cert0253

theorem cert0255 : band (children 8 16 196 3 0 0) 1 1=true := single (children 8 16 196 3 0 0) 1 cert0254

theorem cert0256 : band (children 8 16 196 3 0 0) 0 2=true := join_bands (children 8 16 196 3 0 0) 0 1 1 cert0248 cert0255

theorem cert0260 : band (children 8 16 196 2 16 5) 0 8=true := join_bands (children 8 16 196 2 16 5) 0 4 4 cert0258 cert0259

theorem cert0261 : W51.ForcedSparseSeed.check 8 16 196 3 16 5=true := grow 8 16 196 2 16 5 12 (by decide +kernel) cert0260

theorem cert0262 : band (children 8 16 196 3 0 0) 4 1=true := single (children 8 16 196 3 0 0) 4 cert0261

theorem cert0263 : band (children 8 16 196 3 0 0) 2 3=true := join_bands (children 8 16 196 3 0 0) 2 2 1 cert0257 cert0262

theorem cert0264 : band (children 8 16 196 3 0 0) 0 5=true := join_bands (children 8 16 196 3 0 0) 0 2 3 cert0256 cert0263

theorem cert0265 : W51.ForcedSparseSeed.check 8 16 196 4 0 0=true := grow 8 16 196 3 0 0 4 (by decide +kernel) cert0264

theorem cert0266 : band (roots 8 196) 16 1=true := single (roots 8 196) 16 cert0265

theorem cert0267 : band (roots 8 196) 9 8=true := join_bands (roots 8 196) 9 7 1 cert0243 cert0266

theorem cert0270 : band (roots 8 196) 17 15=true := join_bands (roots 8 196) 17 7 8 cert0268 cert0269

theorem cert0273 : band (children 8 32 196 3 0 0) 0 3=true := join_bands (children 8 32 196 3 0 0) 0 1 2 cert0271 cert0272

theorem cert0277 : band (children 8 32 196 2 16 5) 0 9=true := join_bands (children 8 32 196 2 16 5) 0 5 4 cert0275 cert0276

theorem cert0278 : W51.ForcedSparseSeed.check 8 32 196 3 16 5=true := grow 8 32 196 2 16 5 13 (by decide +kernel) cert0277

theorem cert0279 : band (children 8 32 196 3 0 0) 4 1=true := single (children 8 32 196 3 0 0) 4 cert0278

theorem cert0280 : band (children 8 32 196 3 0 0) 3 2=true := join_bands (children 8 32 196 3 0 0) 3 1 1 cert0274 cert0279

theorem cert0281 : band (children 8 32 196 3 0 0) 0 5=true := join_bands (children 8 32 196 3 0 0) 0 3 2 cert0273 cert0280

theorem cert0283 : band (children 8 32 196 3 0 0) 0 6=true := join_bands (children 8 32 196 3 0 0) 0 5 1 cert0281 cert0282

theorem cert0284 : W51.ForcedSparseSeed.check 8 32 196 4 0 0=true := grow 8 32 196 3 0 0 5 (by decide +kernel) cert0283

theorem cert0285 : band (roots 8 196) 32 1=true := single (roots 8 196) 32 cert0284

theorem cert0286 : band (roots 8 196) 17 16=true := join_bands (roots 8 196) 17 15 1 cert0270 cert0285

theorem cert0289 : band (roots 8 196) 33 8=true := join_bands (roots 8 196) 33 3 5 cert0287 cert0288

theorem cert0290 : band (roots 8 196) 17 24=true := join_bands (roots 8 196) 17 16 8 cert0286 cert0289

theorem cert0291 : band (roots 8 196) 9 32=true := join_bands (roots 8 196) 9 8 24 cert0267 cert0290

theorem cert0292 : band (roots 8 196) 1 40=true := join_bands (roots 8 196) 1 8 32 cert0230 cert0291

theorem cert0296 : band (children 8 48 196 3 0 0) 0 14=true := join_bands (children 8 48 196 3 0 0) 0 7 7 cert0294 cert0295

theorem cert0297 : W51.ForcedSparseSeed.check 8 48 196 4 0 0=true := grow 8 48 196 3 0 0 13 (by decide +kernel) cert0296

theorem cert0298 : band (roots 8 196) 48 1=true := single (roots 8 196) 48 cert0297

theorem cert0299 : band (roots 8 196) 41 8=true := join_bands (roots 8 196) 41 7 1 cert0293 cert0298

theorem cert0301 : band (roots 8 196) 41 23=true := join_bands (roots 8 196) 41 8 15 cert0299 cert0300

theorem cert0306 : band (children 8 64 196 1 130 8) 0 63=true := join_bands (children 8 64 196 1 130 8) 0 49 14 cert0304 cert0305

theorem cert0307 : W51.ForcedSparseSeed.check 8 64 196 2 130 8=true := grow 8 64 196 1 130 8 70 (by decide +kernel) cert0306

theorem cert0308 : band (children 8 64 196 2 2 2) 5 1=true := single (children 8 64 196 2 2 2) 5 cert0307

theorem cert0309 : band (children 8 64 196 2 2 2) 0 6=true := join_bands (children 8 64 196 2 2 2) 0 5 1 cert0303 cert0308

theorem cert0311 : band (children 8 64 196 2 2 2) 0 13=true := join_bands (children 8 64 196 2 2 2) 0 6 7 cert0309 cert0310

theorem cert0312 : W51.ForcedSparseSeed.check 8 64 196 3 2 2=true := grow 8 64 196 2 2 2 14 (by decide +kernel) cert0311

theorem cert0313 : band (children 8 64 196 3 0 0) 1 1=true := single (children 8 64 196 3 0 0) 1 cert0312

theorem cert0314 : band (children 8 64 196 3 0 0) 0 2=true := join_bands (children 8 64 196 3 0 0) 0 1 1 cert0302 cert0313

theorem cert0317 : band (children 8 64 196 2 4 3) 0 12=true := join_bands (children 8 64 196 2 4 3) 0 10 2 cert0315 cert0316

theorem cert0318 : W51.ForcedSparseSeed.check 8 64 196 3 4 3=true := grow 8 64 196 2 4 3 14 (by decide +kernel) cert0317

theorem cert0319 : band (children 8 64 196 3 0 0) 2 1=true := single (children 8 64 196 3 0 0) 2 cert0318

theorem cert0320 : band (children 8 64 196 3 0 0) 0 3=true := join_bands (children 8 64 196 3 0 0) 0 2 1 cert0314 cert0319

theorem cert0324 : band (children 8 64 196 1 192 8) 0 63=true := join_bands (children 8 64 196 1 192 8) 0 49 14 cert0322 cert0323

theorem cert0325 : W51.ForcedSparseSeed.check 8 64 196 2 192 8=true := grow 8 64 196 1 192 8 70 (by decide +kernel) cert0324

theorem cert0326 : band (children 8 64 196 2 64 7) 0 1=true := single (children 8 64 196 2 64 7) 0 cert0325

theorem cert0328 : band (children 8 64 196 2 64 7) 0 8=true := join_bands (children 8 64 196 2 64 7) 0 1 7 cert0326 cert0327

theorem cert0329 : W51.ForcedSparseSeed.check 8 64 196 3 64 7=true := grow 8 64 196 2 64 7 14 (by decide +kernel) cert0328

theorem cert0330 : band (children 8 64 196 3 0 0) 6 1=true := single (children 8 64 196 3 0 0) 6 cert0329

theorem cert0331 : band (children 8 64 196 3 0 0) 3 4=true := join_bands (children 8 64 196 3 0 0) 3 3 1 cert0321 cert0330

theorem cert0332 : band (children 8 64 196 3 0 0) 0 7=true := join_bands (children 8 64 196 3 0 0) 0 3 4 cert0320 cert0331

theorem cert0333 : W51.ForcedSparseSeed.check 8 64 196 4 0 0=true := grow 8 64 196 3 0 0 6 (by decide +kernel) cert0332

theorem cert0334 : band (roots 8 196) 64 1=true := single (roots 8 196) 64 cert0333

theorem cert0335 : band (roots 8 196) 41 24=true := join_bands (roots 8 196) 41 23 1 cert0301 cert0334

theorem cert0338 : band (roots 8 196) 65 16=true := join_bands (roots 8 196) 65 6 10 cert0336 cert0337

theorem cert0342 : band (children 8 96 196 3 0 0) 0 15=true := join_bands (children 8 96 196 3 0 0) 0 9 6 cert0340 cert0341

theorem cert0343 : W51.ForcedSparseSeed.check 8 96 196 4 0 0=true := grow 8 96 196 3 0 0 14 (by decide +kernel) cert0342

theorem cert0344 : band (roots 8 196) 96 1=true := single (roots 8 196) 96 cert0343

theorem cert0345 : band (roots 8 196) 81 16=true := join_bands (roots 8 196) 81 15 1 cert0339 cert0344

theorem cert0346 : band (roots 8 196) 65 32=true := join_bands (roots 8 196) 65 16 16 cert0338 cert0345

theorem cert0347 : band (roots 8 196) 41 56=true := join_bands (roots 8 196) 41 24 32 cert0335 cert0346

theorem cert0352 : band (children 8 128 196 2 2 2) 0 14=true := join_bands (children 8 128 196 2 2 2) 0 9 5 cert0350 cert0351

theorem cert0353 : W51.ForcedSparseSeed.check 8 128 196 3 2 2=true := grow 8 128 196 2 2 2 15 (by decide +kernel) cert0352

theorem cert0354 : band (children 8 128 196 3 0 0) 1 1=true := single (children 8 128 196 3 0 0) 1 cert0353

theorem cert0355 : band (children 8 128 196 3 0 0) 0 2=true := join_bands (children 8 128 196 3 0 0) 0 1 1 cert0349 cert0354

theorem cert0358 : band (children 8 128 196 2 4 3) 0 13=true := join_bands (children 8 128 196 2 4 3) 0 10 3 cert0356 cert0357

theorem cert0359 : W51.ForcedSparseSeed.check 8 128 196 3 4 3=true := grow 8 128 196 2 4 3 15 (by decide +kernel) cert0358

theorem cert0360 : band (children 8 128 196 3 0 0) 2 1=true := single (children 8 128 196 3 0 0) 2 cert0359

theorem cert0361 : band (children 8 128 196 3 0 0) 0 3=true := join_bands (children 8 128 196 3 0 0) 0 2 1 cert0355 cert0360

theorem cert0364 : band (children 8 128 196 2 8 4) 0 12=true := join_bands (children 8 128 196 2 8 4) 0 7 5 cert0362 cert0363

theorem cert0365 : W51.ForcedSparseSeed.check 8 128 196 3 8 4=true := grow 8 128 196 2 8 4 15 (by decide +kernel) cert0364

theorem cert0366 : band (children 8 128 196 3 0 0) 3 1=true := single (children 8 128 196 3 0 0) 3 cert0365

theorem cert0369 : band (children 8 128 196 2 16 5) 0 11=true := join_bands (children 8 128 196 2 16 5) 0 8 3 cert0367 cert0368

theorem cert0370 : W51.ForcedSparseSeed.check 8 128 196 3 16 5=true := grow 8 128 196 2 16 5 15 (by decide +kernel) cert0369

theorem cert0371 : band (children 8 128 196 3 0 0) 4 1=true := single (children 8 128 196 3 0 0) 4 cert0370

theorem cert0372 : band (children 8 128 196 3 0 0) 3 2=true := join_bands (children 8 128 196 3 0 0) 3 1 1 cert0366 cert0371

theorem cert0373 : band (children 8 128 196 3 0 0) 0 5=true := join_bands (children 8 128 196 3 0 0) 0 3 2 cert0361 cert0372

theorem cert0377 : band (children 8 128 196 2 64 7) 0 13=true := join_bands (children 8 128 196 2 64 7) 0 8 5 cert0375 cert0376

theorem cert0379 : band (children 8 128 196 2 64 7) 0 25=true := join_bands (children 8 128 196 2 64 7) 0 13 12 cert0377 cert0378

theorem cert0380 : W51.ForcedSparseSeed.check 8 128 196 3 64 7=true := grow 8 128 196 2 64 7 31 (by decide +kernel) cert0379

theorem cert0381 : band (children 8 128 196 3 0 0) 6 1=true := single (children 8 128 196 3 0 0) 6 cert0380

theorem cert0382 : band (children 8 128 196 3 0 0) 5 2=true := join_bands (children 8 128 196 3 0 0) 5 1 1 cert0374 cert0381

theorem cert0384 : band (children 8 128 196 3 0 0) 5 3=true := join_bands (children 8 128 196 3 0 0) 5 2 1 cert0382 cert0383

theorem cert0385 : band (children 8 128 196 3 0 0) 0 8=true := join_bands (children 8 128 196 3 0 0) 0 5 3 cert0373 cert0384

theorem cert0386 : W51.ForcedSparseSeed.check 8 128 196 4 0 0=true := grow 8 128 196 3 0 0 7 (by decide +kernel) cert0385

theorem cert0387 : band (roots 8 196) 128 1=true := single (roots 8 196) 128 cert0386

theorem cert0388 : band (roots 8 196) 97 32=true := join_bands (roots 8 196) 97 31 1 cert0348 cert0387

theorem cert0389 : band (roots 8 196) 41 88=true := join_bands (roots 8 196) 41 56 32 cert0347 cert0388

theorem cert0392 : band (roots 8 196) 129 8=true := join_bands (roots 8 196) 129 6 2 cert0390 cert0391

theorem cert0394 : band (roots 8 196) 129 16=true := join_bands (roots 8 196) 129 8 8 cert0392 cert0393

theorem cert0397 : band (roots 8 196) 145 26=true := join_bands (roots 8 196) 145 16 10 cert0395 cert0396

theorem cert0398 : band (roots 8 196) 129 42=true := join_bands (roots 8 196) 129 16 26 cert0394 cert0397

theorem cert0402 : band (children 8 192 196 3 0 0) 0 16=true := join_bands (children 8 192 196 3 0 0) 0 10 6 cert0400 cert0401

theorem cert0403 : W51.ForcedSparseSeed.check 8 192 196 4 0 0=true := grow 8 192 196 3 0 0 15 (by decide +kernel) cert0402

theorem cert0404 : band (roots 8 196) 192 1=true := single (roots 8 196) 192 cert0403

theorem cert0405 : band (roots 8 196) 171 22=true := join_bands (roots 8 196) 171 21 1 cert0399 cert0404

theorem cert0408 : band (roots 8 196) 193 63=true := join_bands (roots 8 196) 193 22 41 cert0406 cert0407

theorem cert0409 : band (roots 8 196) 171 85=true := join_bands (roots 8 196) 171 22 63 cert0405 cert0408

theorem cert0410 : band (roots 8 196) 129 127=true := join_bands (roots 8 196) 129 42 85 cert0398 cert0409

theorem cert0411 : band (roots 8 196) 41 215=true := join_bands (roots 8 196) 41 88 127 cert0389 cert0410

theorem cert0412 : band (roots 8 196) 1 255=true := join_bands (roots 8 196) 1 40 215 cert0292 cert0411

theorem cert0415 : band (children 9 1 240 2 1 1) 0 4=true := join_bands (children 9 1 240 2 1 1) 0 2 2 cert0413 cert0414

theorem cert0418 : band (children 9 1 240 2 1 1) 4 8=true := join_bands (children 9 1 240 2 1 1) 4 7 1 cert0416 cert0417

theorem cert0419 : band (children 9 1 240 2 1 1) 0 12=true := join_bands (children 9 1 240 2 1 1) 0 4 8 cert0415 cert0418

theorem cert0422 : band (children 9 1 240 2 1 1) 12 22=true := join_bands (children 9 1 240 2 1 1) 12 13 9 cert0420 cert0421

theorem cert0423 : band (children 9 1 240 2 1 1) 0 34=true := join_bands (children 9 1 240 2 1 1) 0 12 22 cert0419 cert0422

theorem cert0426 : band (children 9 1 240 2 1 1) 34 5=true := join_bands (children 9 1 240 2 1 1) 34 4 1 cert0424 cert0425

theorem cert0428 : band (children 9 1 240 2 1 1) 34 6=true := join_bands (children 9 1 240 2 1 1) 34 5 1 cert0426 cert0427

theorem cert0430 : band (children 9 1 240 2 1 1) 34 14=true := join_bands (children 9 1 240 2 1 1) 34 6 8 cert0428 cert0429

theorem cert0433 : band (children 9 1 240 2 1 1) 48 2=true := join_bands (children 9 1 240 2 1 1) 48 1 1 cert0431 cert0432

theorem cert0435 : band (children 9 1 240 2 1 1) 48 3=true := join_bands (children 9 1 240 2 1 1) 48 2 1 cert0433 cert0434

theorem cert0436 : band (children 9 1 240 2 1 1) 34 17=true := join_bands (children 9 1 240 2 1 1) 34 14 3 cert0430 cert0435

theorem cert0437 : band (children 9 1 240 2 1 1) 0 51=true := join_bands (children 9 1 240 2 1 1) 0 34 17 cert0423 cert0436

theorem cert0440 : band (children 9 1 240 2 1 1) 51 9=true := join_bands (children 9 1 240 2 1 1) 51 5 4 cert0438 cert0439

theorem cert0443 : band (children 9 1 240 2 1 1) 60 4=true := join_bands (children 9 1 240 2 1 1) 60 3 1 cert0441 cert0442

theorem cert0444 : band (children 9 1 240 2 1 1) 51 13=true := join_bands (children 9 1 240 2 1 1) 51 9 4 cert0440 cert0443

theorem cert0447 : band (children 9 1 240 2 1 1) 64 10=true := join_bands (children 9 1 240 2 1 1) 64 6 4 cert0445 cert0446

theorem cert0449 : band (children 9 1 240 2 1 1) 64 11=true := join_bands (children 9 1 240 2 1 1) 64 10 1 cert0447 cert0448

theorem cert0450 : band (children 9 1 240 2 1 1) 51 24=true := join_bands (children 9 1 240 2 1 1) 51 13 11 cert0444 cert0449

theorem cert0453 : band (children 9 1 240 2 1 1) 75 2=true := join_bands (children 9 1 240 2 1 1) 75 1 1 cert0451 cert0452

theorem cert0455 : band (children 9 1 240 2 1 1) 75 3=true := join_bands (children 9 1 240 2 1 1) 75 2 1 cert0453 cert0454

theorem cert0458 : band (children 9 1 240 2 1 1) 78 2=true := join_bands (children 9 1 240 2 1 1) 78 1 1 cert0456 cert0457

theorem cert0460 : band (children 9 1 240 2 1 1) 78 3=true := join_bands (children 9 1 240 2 1 1) 78 2 1 cert0458 cert0459

theorem cert0461 : band (children 9 1 240 2 1 1) 75 6=true := join_bands (children 9 1 240 2 1 1) 75 3 3 cert0455 cert0460

theorem cert0462 : band (children 9 1 240 2 1 1) 51 30=true := join_bands (children 9 1 240 2 1 1) 51 24 6 cert0450 cert0461

theorem cert0463 : band (children 9 1 240 2 1 1) 0 81=true := join_bands (children 9 1 240 2 1 1) 0 51 30 cert0437 cert0462

theorem cert0464 : W51.ForcedSparseSeed.check 9 1 240 3 1 1=true := grow 9 1 240 2 1 1 81 (by decide +kernel) cert0463

theorem cert0465 : band (children 9 1 240 3 0 0) 0 1=true := single (children 9 1 240 3 0 0) 0 cert0464

theorem cert0466 : W51.ForcedSparseSeed.check 9 1 240 4 0 0=true := grow 9 1 240 3 0 0 0 (by decide +kernel) cert0465

theorem cert0467 : band (roots 9 240) 1 1=true := single (roots 9 240) 1 cert0466

theorem cert0471 : band (children 9 2 240 2 2 2) 0 8=true := join_bands (children 9 2 240 2 2 2) 0 7 1 cert0469 cert0470

theorem cert0473 : band (children 9 2 240 2 2 2) 0 9=true := join_bands (children 9 2 240 2 2 2) 0 8 1 cert0471 cert0472

theorem cert0474 : W51.ForcedSparseSeed.check 9 2 240 3 2 2=true := grow 9 2 240 2 2 2 10 (by decide +kernel) cert0473

theorem cert0475 : band (children 9 2 240 3 0 0) 1 1=true := single (children 9 2 240 3 0 0) 1 cert0474

theorem cert0476 : band (children 9 2 240 3 0 0) 0 2=true := join_bands (children 9 2 240 3 0 0) 0 1 1 cert0468 cert0475

theorem cert0477 : W51.ForcedSparseSeed.check 9 2 240 4 0 0=true := grow 9 2 240 3 0 0 1 (by decide +kernel) cert0476

theorem cert0478 : band (roots 9 240) 2 1=true := single (roots 9 240) 2 cert0477

theorem cert0481 : band (children 9 3 240 3 0 0) 0 5=true := join_bands (children 9 3 240 3 0 0) 0 4 1 cert0479 cert0480

theorem cert0483 : band (children 9 3 240 3 0 0) 0 10=true := join_bands (children 9 3 240 3 0 0) 0 5 5 cert0481 cert0482

theorem cert0484 : W51.ForcedSparseSeed.check 9 3 240 4 0 0=true := grow 9 3 240 3 0 0 9 (by decide +kernel) cert0483

theorem cert0485 : band (roots 9 240) 3 1=true := single (roots 9 240) 3 cert0484

theorem cert0486 : band (roots 9 240) 2 2=true := join_bands (roots 9 240) 2 1 1 cert0478 cert0485

theorem cert0490 : band (children 9 4 240 2 4 3) 0 6=true := join_bands (children 9 4 240 2 4 3) 0 5 1 cert0488 cert0489

theorem cert0492 : band (children 9 4 240 2 4 3) 0 9=true := join_bands (children 9 4 240 2 4 3) 0 6 3 cert0490 cert0491

theorem cert0493 : W51.ForcedSparseSeed.check 9 4 240 3 4 3=true := grow 9 4 240 2 4 3 11 (by decide +kernel) cert0492

theorem cert0494 : band (children 9 4 240 3 0 0) 2 1=true := single (children 9 4 240 3 0 0) 2 cert0493

theorem cert0495 : band (children 9 4 240 3 0 0) 0 3=true := join_bands (children 9 4 240 3 0 0) 0 2 1 cert0487 cert0494

theorem cert0496 : W51.ForcedSparseSeed.check 9 4 240 4 0 0=true := grow 9 4 240 3 0 0 2 (by decide +kernel) cert0495

theorem cert0497 : band (roots 9 240) 4 1=true := single (roots 9 240) 4 cert0496

theorem cert0498 : band (roots 9 240) 2 3=true := join_bands (roots 9 240) 2 2 1 cert0486 cert0497

theorem cert0502 : band (children 9 6 240 3 0 0) 0 7=true := join_bands (children 9 6 240 3 0 0) 0 6 1 cert0500 cert0501

theorem cert0504 : band (children 9 6 240 3 0 0) 0 11=true := join_bands (children 9 6 240 3 0 0) 0 7 4 cert0502 cert0503

theorem cert0505 : W51.ForcedSparseSeed.check 9 6 240 4 0 0=true := grow 9 6 240 3 0 0 10 (by decide +kernel) cert0504

theorem cert0506 : band (roots 9 240) 6 1=true := single (roots 9 240) 6 cert0505

theorem cert0507 : band (roots 9 240) 5 2=true := join_bands (roots 9 240) 5 1 1 cert0499 cert0506

theorem cert0508 : band (roots 9 240) 2 5=true := join_bands (roots 9 240) 2 3 2 cert0498 cert0507

theorem cert0509 : band (roots 9 240) 1 6=true := join_bands (roots 9 240) 1 1 5 cert0467 cert0508

theorem cert0513 : band (children 9 8 240 2 1 1) 0 6=true := join_bands (children 9 8 240 2 1 1) 0 4 2 cert0511 cert0512

theorem cert0515 : band (children 9 8 240 2 1 1) 0 12=true := join_bands (children 9 8 240 2 1 1) 0 6 6 cert0513 cert0514

theorem cert0516 : W51.ForcedSparseSeed.check 9 8 240 3 1 1=true := grow 9 8 240 2 1 1 12 (by decide +kernel) cert0515

theorem cert0517 : band (children 9 8 240 3 0 0) 0 1=true := single (children 9 8 240 3 0 0) 0 cert0516

theorem cert0519 : band (children 9 8 240 3 0 0) 0 2=true := join_bands (children 9 8 240 3 0 0) 0 1 1 cert0517 cert0518

theorem cert0522 : band (children 9 8 240 2 4 3) 0 8=true := join_bands (children 9 8 240 2 4 3) 0 5 3 cert0520 cert0521

theorem cert0525 : band (children 9 8 240 2 4 3) 8 8=true := join_bands (children 9 8 240 2 4 3) 8 4 4 cert0523 cert0524

theorem cert0526 : band (children 9 8 240 2 4 3) 0 16=true := join_bands (children 9 8 240 2 4 3) 0 8 8 cert0522 cert0525

theorem cert0529 : band (children 9 8 240 2 4 3) 16 7=true := join_bands (children 9 8 240 2 4 3) 16 5 2 cert0527 cert0528

theorem cert0531 : band (children 9 8 240 2 4 3) 16 9=true := join_bands (children 9 8 240 2 4 3) 16 7 2 cert0529 cert0530

theorem cert0532 : band (children 9 8 240 2 4 3) 0 25=true := join_bands (children 9 8 240 2 4 3) 0 16 9 cert0526 cert0531

theorem cert0535 : band (children 9 8 240 2 4 3) 25 9=true := join_bands (children 9 8 240 2 4 3) 25 4 5 cert0533 cert0534

theorem cert0537 : band (children 9 8 240 2 4 3) 25 15=true := join_bands (children 9 8 240 2 4 3) 25 9 6 cert0535 cert0536

theorem cert0541 : band (children 9 8 240 1 140737488355332 48) 0 55=true := join_bands (children 9 8 240 1 140737488355332 48) 0 25 30 cert0539 cert0540

theorem cert0542 : W51.ForcedSparseSeed.check 9 8 240 2 140737488355332 48=true := grow 9 8 240 1 140737488355332 48 102 (by decide +kernel) cert0541

theorem cert0543 : band (children 9 8 240 2 4 3) 44 1=true := single (children 9 8 240 2 4 3) 44 cert0542

theorem cert0544 : band (children 9 8 240 2 4 3) 40 5=true := join_bands (children 9 8 240 2 4 3) 40 4 1 cert0538 cert0543

theorem cert0546 : band (children 9 8 240 2 4 3) 40 6=true := join_bands (children 9 8 240 2 4 3) 40 5 1 cert0544 cert0545

theorem cert0547 : band (children 9 8 240 2 4 3) 25 21=true := join_bands (children 9 8 240 2 4 3) 25 15 6 cert0537 cert0546

theorem cert0548 : band (children 9 8 240 2 4 3) 0 46=true := join_bands (children 9 8 240 2 4 3) 0 25 21 cert0532 cert0547

theorem cert0549 : W51.ForcedSparseSeed.check 9 8 240 3 4 3=true := grow 9 8 240 2 4 3 48 (by decide +kernel) cert0548

theorem cert0550 : band (children 9 8 240 3 0 0) 2 1=true := single (children 9 8 240 3 0 0) 2 cert0549

theorem cert0551 : band (children 9 8 240 3 0 0) 0 3=true := join_bands (children 9 8 240 3 0 0) 0 2 1 cert0519 cert0550

theorem cert0554 : band (children 9 8 240 2 8 4) 0 9=true := join_bands (children 9 8 240 2 8 4) 0 6 3 cert0552 cert0553

theorem cert0555 : W51.ForcedSparseSeed.check 9 8 240 3 8 4=true := grow 9 8 240 2 8 4 12 (by decide +kernel) cert0554

theorem cert0556 : band (children 9 8 240 3 0 0) 3 1=true := single (children 9 8 240 3 0 0) 3 cert0555

theorem cert0557 : band (children 9 8 240 3 0 0) 0 4=true := join_bands (children 9 8 240 3 0 0) 0 3 1 cert0551 cert0556

theorem cert0558 : W51.ForcedSparseSeed.check 9 8 240 4 0 0=true := grow 9 8 240 3 0 0 3 (by decide +kernel) cert0557

theorem cert0559 : band (roots 9 240) 8 1=true := single (roots 9 240) 8 cert0558

theorem cert0560 : band (roots 9 240) 7 2=true := join_bands (roots 9 240) 7 1 1 cert0510 cert0559

theorem cert0564 : band (children 9 12 240 3 0 0) 0 5=true := join_bands (children 9 12 240 3 0 0) 0 4 1 cert0562 cert0563

theorem cert0566 : band (children 9 12 240 3 0 0) 0 7=true := join_bands (children 9 12 240 3 0 0) 0 5 2 cert0564 cert0565

theorem cert0568 : band (children 9 12 240 3 0 0) 0 12=true := join_bands (children 9 12 240 3 0 0) 0 7 5 cert0566 cert0567

theorem cert0569 : W51.ForcedSparseSeed.check 9 12 240 4 0 0=true := grow 9 12 240 3 0 0 11 (by decide +kernel) cert0568

theorem cert0570 : band (roots 9 240) 12 1=true := single (roots 9 240) 12 cert0569

theorem cert0571 : band (roots 9 240) 9 4=true := join_bands (roots 9 240) 9 3 1 cert0561 cert0570

theorem cert0573 : band (roots 9 240) 9 7=true := join_bands (roots 9 240) 9 4 3 cert0571 cert0572

theorem cert0576 : band (children 9 16 240 2 1 1) 0 13=true := join_bands (children 9 16 240 2 1 1) 0 8 5 cert0574 cert0575

theorem cert0577 : W51.ForcedSparseSeed.check 9 16 240 3 1 1=true := grow 9 16 240 2 1 1 13 (by decide +kernel) cert0576

theorem cert0578 : band (children 9 16 240 3 0 0) 0 1=true := single (children 9 16 240 3 0 0) 0 cert0577

theorem cert0581 : band (children 9 16 240 2 2 2) 0 13=true := join_bands (children 9 16 240 2 2 2) 0 7 6 cert0579 cert0580

theorem cert0584 : band (children 9 16 240 2 2 2) 13 8=true := join_bands (children 9 16 240 2 2 2) 13 3 5 cert0582 cert0583

theorem cert0585 : band (children 9 16 240 2 2 2) 0 21=true := join_bands (children 9 16 240 2 2 2) 0 13 8 cert0581 cert0584

theorem cert0586 : W51.ForcedSparseSeed.check 9 16 240 3 2 2=true := grow 9 16 240 2 2 2 22 (by decide +kernel) cert0585

theorem cert0587 : band (children 9 16 240 3 0 0) 1 1=true := single (children 9 16 240 3 0 0) 1 cert0586

theorem cert0588 : band (children 9 16 240 3 0 0) 0 2=true := join_bands (children 9 16 240 3 0 0) 0 1 1 cert0578 cert0587

theorem cert0592 : band (children 9 16 240 2 16 5) 0 9=true := join_bands (children 9 16 240 2 16 5) 0 5 4 cert0590 cert0591

theorem cert0593 : W51.ForcedSparseSeed.check 9 16 240 3 16 5=true := grow 9 16 240 2 16 5 13 (by decide +kernel) cert0592

theorem cert0594 : band (children 9 16 240 3 0 0) 4 1=true := single (children 9 16 240 3 0 0) 4 cert0593

theorem cert0595 : band (children 9 16 240 3 0 0) 2 3=true := join_bands (children 9 16 240 3 0 0) 2 2 1 cert0589 cert0594

theorem cert0596 : band (children 9 16 240 3 0 0) 0 5=true := join_bands (children 9 16 240 3 0 0) 0 2 3 cert0588 cert0595

theorem cert0597 : W51.ForcedSparseSeed.check 9 16 240 4 0 0=true := grow 9 16 240 3 0 0 4 (by decide +kernel) cert0596

theorem cert0598 : band (roots 9 240) 16 1=true := single (roots 9 240) 16 cert0597

theorem cert0599 : band (roots 9 240) 9 8=true := join_bands (roots 9 240) 9 7 1 cert0573 cert0598

theorem cert0603 : band (children 9 24 240 3 0 0) 0 13=true := join_bands (children 9 24 240 3 0 0) 0 9 4 cert0601 cert0602

theorem cert0604 : W51.ForcedSparseSeed.check 9 24 240 4 0 0=true := grow 9 24 240 3 0 0 12 (by decide +kernel) cert0603

theorem cert0605 : band (roots 9 240) 24 1=true := single (roots 9 240) 24 cert0604

theorem cert0606 : band (roots 9 240) 17 8=true := join_bands (roots 9 240) 17 7 1 cert0600 cert0605

theorem cert0607 : band (roots 9 240) 9 16=true := join_bands (roots 9 240) 9 8 8 cert0599 cert0606

theorem cert0608 : band (roots 9 240) 7 18=true := join_bands (roots 9 240) 7 2 16 cert0560 cert0607

theorem cert0609 : band (roots 9 240) 1 24=true := join_bands (roots 9 240) 1 6 18 cert0509 cert0608

theorem cert0613 : band (children 9 32 240 2 1 1) 0 15=true := join_bands (children 9 32 240 2 1 1) 0 10 5 cert0611 cert0612

theorem cert0616 : band (children 9 32 240 2 1 1) 15 4=true := join_bands (children 9 32 240 2 1 1) 15 3 1 cert0614 cert0615

theorem cert0617 : band (children 9 32 240 2 1 1) 0 19=true := join_bands (children 9 32 240 2 1 1) 0 15 4 cert0613 cert0616

theorem cert0620 : band (children 9 32 240 2 1 1) 19 7=true := join_bands (children 9 32 240 2 1 1) 19 5 2 cert0618 cert0619

theorem cert0621 : band (children 9 32 240 2 1 1) 0 26=true := join_bands (children 9 32 240 2 1 1) 0 19 7 cert0617 cert0620

theorem cert0624 : band (children 9 32 240 2 1 1) 26 10=true := join_bands (children 9 32 240 2 1 1) 26 7 3 cert0622 cert0623

theorem cert0626 : band (children 9 32 240 2 1 1) 26 17=true := join_bands (children 9 32 240 2 1 1) 26 10 7 cert0624 cert0625

theorem cert0629 : band (children 9 32 240 2 1 1) 43 7=true := join_bands (children 9 32 240 2 1 1) 43 4 3 cert0627 cert0628

theorem cert0630 : band (children 9 32 240 2 1 1) 26 24=true := join_bands (children 9 32 240 2 1 1) 26 17 7 cert0626 cert0629

theorem cert0631 : band (children 9 32 240 2 1 1) 0 50=true := join_bands (children 9 32 240 2 1 1) 0 26 24 cert0621 cert0630

theorem cert0632 : W51.ForcedSparseSeed.check 9 32 240 3 1 1=true := grow 9 32 240 2 1 1 50 (by decide +kernel) cert0631

theorem cert0633 : band (children 9 32 240 3 0 0) 0 1=true := single (children 9 32 240 3 0 0) 0 cert0632

theorem cert0637 : band (children 9 32 240 2 4 3) 0 2=true := join_bands (children 9 32 240 2 4 3) 0 1 1 cert0635 cert0636

theorem cert0639 : band (children 9 32 240 2 4 3) 0 3=true := join_bands (children 9 32 240 2 4 3) 0 2 1 cert0637 cert0638

theorem cert0640 : W51.ForcedSparseSeed.check 9 32 240 3 4 3=true := grow 9 32 240 2 4 3 5 (by decide +kernel) cert0639

theorem cert0641 : band (children 9 32 240 3 0 0) 2 1=true := single (children 9 32 240 3 0 0) 2 cert0640

theorem cert0642 : band (children 9 32 240 3 0 0) 1 2=true := join_bands (children 9 32 240 3 0 0) 1 1 1 cert0634 cert0641

theorem cert0645 : band (children 9 32 240 2 8 4) 0 2=true := join_bands (children 9 32 240 2 8 4) 0 1 1 cert0643 cert0644

theorem cert0646 : W51.ForcedSparseSeed.check 9 32 240 3 8 4=true := grow 9 32 240 2 8 4 5 (by decide +kernel) cert0645

theorem cert0647 : band (children 9 32 240 3 0 0) 3 1=true := single (children 9 32 240 3 0 0) 3 cert0646

theorem cert0648 : band (children 9 32 240 3 0 0) 1 3=true := join_bands (children 9 32 240 3 0 0) 1 2 1 cert0642 cert0647

theorem cert0649 : band (children 9 32 240 3 0 0) 0 4=true := join_bands (children 9 32 240 3 0 0) 0 1 3 cert0633 cert0648

theorem cert0652 : band (children 9 32 240 2 16 5) 0 13=true := join_bands (children 9 32 240 2 16 5) 0 11 2 cert0650 cert0651

theorem cert0654 : band (children 9 32 240 2 16 5) 0 23=true := join_bands (children 9 32 240 2 16 5) 0 13 10 cert0652 cert0653

theorem cert0657 : band (children 9 32 240 2 16 5) 23 8=true := join_bands (children 9 32 240 2 16 5) 23 4 4 cert0655 cert0656

theorem cert0659 : band (children 9 32 240 2 16 5) 23 10=true := join_bands (children 9 32 240 2 16 5) 23 8 2 cert0657 cert0658

theorem cert0660 : band (children 9 32 240 2 16 5) 0 33=true := join_bands (children 9 32 240 2 16 5) 0 23 10 cert0654 cert0659

theorem cert0663 : band (children 9 32 240 2 16 5) 33 10=true := join_bands (children 9 32 240 2 16 5) 33 8 2 cert0661 cert0662

theorem cert0665 : band (children 9 32 240 2 16 5) 33 16=true := join_bands (children 9 32 240 2 16 5) 33 10 6 cert0663 cert0664

theorem cert0668 : band (children 9 32 240 2 16 5) 49 3=true := join_bands (children 9 32 240 2 16 5) 49 2 1 cert0666 cert0667

theorem cert0669 : band (children 9 32 240 2 16 5) 33 19=true := join_bands (children 9 32 240 2 16 5) 33 16 3 cert0665 cert0668

theorem cert0670 : band (children 9 32 240 2 16 5) 0 52=true := join_bands (children 9 32 240 2 16 5) 0 33 19 cert0660 cert0669

theorem cert0673 : band (children 9 32 240 2 16 5) 52 4=true := join_bands (children 9 32 240 2 16 5) 52 2 2 cert0671 cert0672

theorem cert0675 : band (children 9 32 240 2 16 5) 52 5=true := join_bands (children 9 32 240 2 16 5) 52 4 1 cert0673 cert0674

theorem cert0679 : band (children 9 32 240 1 9223372036854775824 64) 0 32=true := join_bands (children 9 32 240 1 9223372036854775824 64) 0 20 12 cert0677 cert0678

theorem cert0680 : W51.ForcedSparseSeed.check 9 32 240 2 9223372036854775824 64=true := grow 9 32 240 1 9223372036854775824 64 95 (by decide +kernel) cert0679

theorem cert0681 : band (children 9 32 240 2 16 5) 58 1=true := single (children 9 32 240 2 16 5) 58 cert0680

theorem cert0682 : band (children 9 32 240 2 16 5) 57 2=true := join_bands (children 9 32 240 2 16 5) 57 1 1 cert0676 cert0681

theorem cert0683 : band (children 9 32 240 2 16 5) 52 7=true := join_bands (children 9 32 240 2 16 5) 52 5 2 cert0675 cert0682

theorem cert0686 : band (children 9 32 240 2 16 5) 59 6=true := join_bands (children 9 32 240 2 16 5) 59 2 4 cert0684 cert0685

theorem cert0687 : band (children 9 32 240 2 16 5) 52 13=true := join_bands (children 9 32 240 2 16 5) 52 7 6 cert0683 cert0686

theorem cert0691 : band (children 9 32 240 1 4722366482869645213712 73) 0 50=true := join_bands (children 9 32 240 1 4722366482869645213712 73) 0 27 23 cert0689 cert0690

theorem cert0692 : W51.ForcedSparseSeed.check 9 32 240 2 4722366482869645213712 73=true := grow 9 32 240 1 4722366482869645213712 73 122 (by decide +kernel) cert0691

theorem cert0693 : band (children 9 32 240 2 16 5) 67 1=true := single (children 9 32 240 2 16 5) 67 cert0692

theorem cert0694 : band (children 9 32 240 2 16 5) 65 3=true := join_bands (children 9 32 240 2 16 5) 65 2 1 cert0688 cert0693

theorem cert0696 : band (children 9 32 240 2 16 5) 65 4=true := join_bands (children 9 32 240 2 16 5) 65 3 1 cert0694 cert0695

theorem cert0699 : band (children 9 32 240 2 16 5) 69 3=true := join_bands (children 9 32 240 2 16 5) 69 2 1 cert0697 cert0698

theorem cert0701 : band (children 9 32 240 2 16 5) 69 4=true := join_bands (children 9 32 240 2 16 5) 69 3 1 cert0699 cert0700

theorem cert0702 : band (children 9 32 240 2 16 5) 65 8=true := join_bands (children 9 32 240 2 16 5) 65 4 4 cert0696 cert0701

theorem cert0703 : band (children 9 32 240 2 16 5) 52 21=true := join_bands (children 9 32 240 2 16 5) 52 13 8 cert0687 cert0702

theorem cert0704 : band (children 9 32 240 2 16 5) 0 73=true := join_bands (children 9 32 240 2 16 5) 0 52 21 cert0670 cert0703

theorem cert0705 : W51.ForcedSparseSeed.check 9 32 240 3 16 5=true := grow 9 32 240 2 16 5 77 (by decide +kernel) cert0704

theorem cert0706 : band (children 9 32 240 3 0 0) 4 1=true := single (children 9 32 240 3 0 0) 4 cert0705

theorem cert0707 : band (children 9 32 240 3 0 0) 0 5=true := join_bands (children 9 32 240 3 0 0) 0 4 1 cert0649 cert0706

theorem cert0710 : band (children 9 32 240 2 32 6) 0 5=true := join_bands (children 9 32 240 2 32 6) 0 4 1 cert0708 cert0709

theorem cert0712 : band (children 9 32 240 2 32 6) 0 9=true := join_bands (children 9 32 240 2 32 6) 0 5 4 cert0710 cert0711

theorem cert0713 : W51.ForcedSparseSeed.check 9 32 240 3 32 6=true := grow 9 32 240 2 32 6 14 (by decide +kernel) cert0712

theorem cert0714 : band (children 9 32 240 3 0 0) 5 1=true := single (children 9 32 240 3 0 0) 5 cert0713

theorem cert0715 : band (children 9 32 240 3 0 0) 0 6=true := join_bands (children 9 32 240 3 0 0) 0 5 1 cert0707 cert0714

theorem cert0716 : W51.ForcedSparseSeed.check 9 32 240 4 0 0=true := grow 9 32 240 3 0 0 5 (by decide +kernel) cert0715

theorem cert0717 : band (roots 9 240) 32 1=true := single (roots 9 240) 32 cert0716

theorem cert0718 : band (roots 9 240) 25 8=true := join_bands (roots 9 240) 25 7 1 cert0610 cert0717

theorem cert0721 : band (children 9 33 240 2 1 1) 0 50=true := join_bands (children 9 33 240 2 1 1) 0 34 16 cert0719 cert0720

theorem cert0722 : W51.ForcedSparseSeed.check 9 33 240 3 1 1=true := grow 9 33 240 2 1 1 50 (by decide +kernel) cert0721

theorem cert0723 : band (children 9 33 240 3 0 0) 0 1=true := single (children 9 33 240 3 0 0) 0 cert0722

theorem cert0724 : W51.ForcedSparseSeed.check 9 33 240 4 0 0=true := grow 9 33 240 3 0 0 0 (by decide +kernel) cert0723

theorem cert0725 : band (roots 9 240) 33 1=true := single (roots 9 240) 33 cert0724

theorem cert0727 : band (roots 9 240) 33 2=true := join_bands (roots 9 240) 33 1 1 cert0725 cert0726

theorem cert0730 : band (roots 9 240) 35 13=true := join_bands (roots 9 240) 35 6 7 cert0728 cert0729

theorem cert0731 : band (roots 9 240) 33 15=true := join_bands (roots 9 240) 33 2 13 cert0727 cert0730

theorem cert0735 : band (children 9 48 240 2 4 3) 0 39=true := join_bands (children 9 48 240 2 4 3) 0 31 8 cert0733 cert0734

theorem cert0736 : W51.ForcedSparseSeed.check 9 48 240 3 4 3=true := grow 9 48 240 2 4 3 41 (by decide +kernel) cert0735

theorem cert0737 : band (children 9 48 240 3 0 0) 2 1=true := single (children 9 48 240 3 0 0) 2 cert0736

theorem cert0738 : band (children 9 48 240 3 0 0) 0 3=true := join_bands (children 9 48 240 3 0 0) 0 2 1 cert0732 cert0737

theorem cert0741 : band (children 9 48 240 3 0 0) 3 11=true := join_bands (children 9 48 240 3 0 0) 3 7 4 cert0739 cert0740

theorem cert0742 : band (children 9 48 240 3 0 0) 0 14=true := join_bands (children 9 48 240 3 0 0) 0 3 11 cert0738 cert0741

theorem cert0743 : W51.ForcedSparseSeed.check 9 48 240 4 0 0=true := grow 9 48 240 3 0 0 13 (by decide +kernel) cert0742

theorem cert0744 : band (roots 9 240) 48 1=true := single (roots 9 240) 48 cert0743

theorem cert0745 : band (roots 9 240) 33 16=true := join_bands (roots 9 240) 33 15 1 cert0731 cert0744

theorem cert0747 : band (roots 9 240) 33 31=true := join_bands (roots 9 240) 33 16 15 cert0745 cert0746

theorem cert0751 : band (children 9 64 240 2 2 2) 0 9=true := join_bands (children 9 64 240 2 2 2) 0 7 2 cert0749 cert0750

theorem cert0753 : band (children 9 64 240 2 2 2) 0 14=true := join_bands (children 9 64 240 2 2 2) 0 9 5 cert0751 cert0752

theorem cert0754 : W51.ForcedSparseSeed.check 9 64 240 3 2 2=true := grow 9 64 240 2 2 2 15 (by decide +kernel) cert0753

theorem cert0755 : band (children 9 64 240 3 0 0) 1 1=true := single (children 9 64 240 3 0 0) 1 cert0754

theorem cert0756 : band (children 9 64 240 3 0 0) 0 2=true := join_bands (children 9 64 240 3 0 0) 0 1 1 cert0748 cert0755

theorem cert0759 : band (children 9 64 240 2 4 3) 0 9=true := join_bands (children 9 64 240 2 4 3) 0 8 1 cert0757 cert0758

theorem cert0761 : band (children 9 64 240 2 4 3) 0 13=true := join_bands (children 9 64 240 2 4 3) 0 9 4 cert0759 cert0760

theorem cert0762 : W51.ForcedSparseSeed.check 9 64 240 3 4 3=true := grow 9 64 240 2 4 3 15 (by decide +kernel) cert0761

theorem cert0763 : band (children 9 64 240 3 0 0) 2 1=true := single (children 9 64 240 3 0 0) 2 cert0762

theorem cert0764 : band (children 9 64 240 3 0 0) 0 3=true := join_bands (children 9 64 240 3 0 0) 0 2 1 cert0756 cert0763

theorem cert0767 : band (children 9 64 240 3 0 0) 3 3=true := join_bands (children 9 64 240 3 0 0) 3 2 1 cert0765 cert0766

theorem cert0768 : band (children 9 64 240 3 0 0) 0 6=true := join_bands (children 9 64 240 3 0 0) 0 3 3 cert0764 cert0767

theorem cert0771 : band (children 9 64 240 2 64 7) 0 10=true := join_bands (children 9 64 240 2 64 7) 0 4 6 cert0769 cert0770

theorem cert0774 : band (children 9 64 240 2 64 7) 10 11=true := join_bands (children 9 64 240 2 64 7) 10 6 5 cert0772 cert0773

theorem cert0775 : band (children 9 64 240 2 64 7) 0 21=true := join_bands (children 9 64 240 2 64 7) 0 10 11 cert0771 cert0774

theorem cert0778 : band (children 9 64 240 2 64 7) 21 7=true := join_bands (children 9 64 240 2 64 7) 21 2 5 cert0776 cert0777

theorem cert0781 : band (children 9 64 240 2 64 7) 28 8=true := join_bands (children 9 64 240 2 64 7) 28 7 1 cert0779 cert0780

theorem cert0782 : band (children 9 64 240 2 64 7) 21 15=true := join_bands (children 9 64 240 2 64 7) 21 7 8 cert0778 cert0781

theorem cert0783 : band (children 9 64 240 2 64 7) 0 36=true := join_bands (children 9 64 240 2 64 7) 0 21 15 cert0775 cert0782

theorem cert0784 : W51.ForcedSparseSeed.check 9 64 240 3 64 7=true := grow 9 64 240 2 64 7 42 (by decide +kernel) cert0783

theorem cert0785 : band (children 9 64 240 3 0 0) 6 1=true := single (children 9 64 240 3 0 0) 6 cert0784

theorem cert0786 : band (children 9 64 240 3 0 0) 0 7=true := join_bands (children 9 64 240 3 0 0) 0 6 1 cert0768 cert0785

theorem cert0787 : W51.ForcedSparseSeed.check 9 64 240 4 0 0=true := grow 9 64 240 3 0 0 6 (by decide +kernel) cert0786

theorem cert0788 : band (roots 9 240) 64 1=true := single (roots 9 240) 64 cert0787

theorem cert0789 : band (roots 9 240) 33 32=true := join_bands (roots 9 240) 33 31 1 cert0747 cert0788

theorem cert0792 : band (roots 9 240) 65 6=true := join_bands (roots 9 240) 65 3 3 cert0790 cert0791

theorem cert0793 : band (roots 9 240) 33 38=true := join_bands (roots 9 240) 33 32 6 cert0789 cert0792

theorem cert0794 : band (roots 9 240) 25 46=true := join_bands (roots 9 240) 25 8 38 cert0718 cert0793

theorem cert0795 : band (roots 9 240) 1 70=true := join_bands (roots 9 240) 1 24 46 cert0609 cert0794

theorem cert0798 : band (roots 9 240) 71 6=true := join_bands (roots 9 240) 71 2 4 cert0796 cert0797

theorem cert0800 : band (roots 9 240) 71 18=true := join_bands (roots 9 240) 71 6 12 cert0798 cert0799

theorem cert0804 : band (children 9 96 240 3 0 0) 0 10=true := join_bands (children 9 96 240 3 0 0) 0 8 2 cert0802 cert0803

theorem cert0806 : band (children 9 96 240 3 0 0) 0 15=true := join_bands (children 9 96 240 3 0 0) 0 10 5 cert0804 cert0805

theorem cert0807 : W51.ForcedSparseSeed.check 9 96 240 4 0 0=true := grow 9 96 240 3 0 0 14 (by decide +kernel) cert0806

theorem cert0808 : band (roots 9 240) 96 1=true := single (roots 9 240) 96 cert0807

theorem cert0809 : band (roots 9 240) 89 8=true := join_bands (roots 9 240) 89 7 1 cert0801 cert0808

theorem cert0810 : band (roots 9 240) 71 26=true := join_bands (roots 9 240) 71 18 8 cert0800 cert0809

theorem cert0812 : band (roots 9 240) 71 57=true := join_bands (roots 9 240) 71 26 31 cert0810 cert0811

theorem cert0816 : band (children 9 128 240 1 5 3) 0 77=true := join_bands (children 9 128 240 1 5 3) 0 52 25 cert0814 cert0815

theorem cert0817 : W51.ForcedSparseSeed.check 9 128 240 2 5 3=true := grow 9 128 240 1 5 3 79 (by decide +kernel) cert0816

theorem cert0818 : band (children 9 128 240 2 1 1) 1 1=true := single (children 9 128 240 2 1 1) 1 cert0817

theorem cert0819 : band (children 9 128 240 2 1 1) 0 2=true := join_bands (children 9 128 240 2 1 1) 0 1 1 cert0813 cert0818

theorem cert0821 : band (children 9 128 240 2 1 1) 0 7=true := join_bands (children 9 128 240 2 1 1) 0 2 5 cert0819 cert0820

theorem cert0822 : W51.ForcedSparseSeed.check 9 128 240 3 1 1=true := grow 9 128 240 2 1 1 7 (by decide +kernel) cert0821

theorem cert0823 : band (children 9 128 240 3 0 0) 0 1=true := single (children 9 128 240 3 0 0) 0 cert0822

theorem cert0826 : band (children 9 128 240 1 6 3) 0 77=true := join_bands (children 9 128 240 1 6 3) 0 52 25 cert0824 cert0825

theorem cert0827 : W51.ForcedSparseSeed.check 9 128 240 2 6 3=true := grow 9 128 240 1 6 3 79 (by decide +kernel) cert0826

theorem cert0828 : band (children 9 128 240 2 2 2) 0 1=true := single (children 9 128 240 2 2 2) 0 cert0827

theorem cert0830 : band (children 9 128 240 2 2 2) 0 15=true := join_bands (children 9 128 240 2 2 2) 0 1 14 cert0828 cert0829

theorem cert0831 : W51.ForcedSparseSeed.check 9 128 240 3 2 2=true := grow 9 128 240 2 2 2 16 (by decide +kernel) cert0830

theorem cert0832 : band (children 9 128 240 3 0 0) 1 1=true := single (children 9 128 240 3 0 0) 1 cert0831

theorem cert0833 : band (children 9 128 240 3 0 0) 0 2=true := join_bands (children 9 128 240 3 0 0) 0 1 1 cert0823 cert0832

theorem cert0836 : band (children 9 128 240 2 4 3) 0 10=true := join_bands (children 9 128 240 2 4 3) 0 3 7 cert0834 cert0835

theorem cert0839 : band (children 9 128 240 2 4 3) 10 7=true := join_bands (children 9 128 240 2 4 3) 10 6 1 cert0837 cert0838

theorem cert0840 : band (children 9 128 240 2 4 3) 0 17=true := join_bands (children 9 128 240 2 4 3) 0 10 7 cert0836 cert0839

theorem cert0843 : band (children 9 128 240 2 4 3) 17 9=true := join_bands (children 9 128 240 2 4 3) 17 3 6 cert0841 cert0842

theorem cert0846 : band (children 9 128 240 2 4 3) 26 7=true := join_bands (children 9 128 240 2 4 3) 26 4 3 cert0844 cert0845

theorem cert0847 : band (children 9 128 240 2 4 3) 17 16=true := join_bands (children 9 128 240 2 4 3) 17 9 7 cert0843 cert0846

theorem cert0848 : band (children 9 128 240 2 4 3) 0 33=true := join_bands (children 9 128 240 2 4 3) 0 17 16 cert0840 cert0847

theorem cert0852 : band (children 9 128 240 1 137438953476 38) 0 78=true := join_bands (children 9 128 240 1 137438953476 38) 0 46 32 cert0850 cert0851

theorem cert0853 : W51.ForcedSparseSeed.check 9 128 240 2 137438953476 38=true := grow 9 128 240 1 137438953476 38 115 (by decide +kernel) cert0852

theorem cert0854 : band (children 9 128 240 2 4 3) 34 1=true := single (children 9 128 240 2 4 3) 34 cert0853

theorem cert0855 : band (children 9 128 240 2 4 3) 33 2=true := join_bands (children 9 128 240 2 4 3) 33 1 1 cert0849 cert0854

theorem cert0857 : band (children 9 128 240 2 4 3) 33 4=true := join_bands (children 9 128 240 2 4 3) 33 2 2 cert0855 cert0856

theorem cert0860 : band (children 9 128 240 2 4 3) 37 10=true := join_bands (children 9 128 240 2 4 3) 37 6 4 cert0858 cert0859

theorem cert0864 : band (children 9 128 240 1 9007199254740996 54) 0 44=true := join_bands (children 9 128 240 1 9007199254740996 54) 0 19 25 cert0862 cert0863

theorem cert0865 : W51.ForcedSparseSeed.check 9 128 240 2 9007199254740996 54=true := grow 9 128 240 1 9007199254740996 54 97 (by decide +kernel) cert0864

theorem cert0866 : band (children 9 128 240 2 4 3) 50 1=true := single (children 9 128 240 2 4 3) 50 cert0865

theorem cert0867 : band (children 9 128 240 2 4 3) 47 4=true := join_bands (children 9 128 240 2 4 3) 47 3 1 cert0861 cert0866

theorem cert0868 : band (children 9 128 240 2 4 3) 37 14=true := join_bands (children 9 128 240 2 4 3) 37 10 4 cert0860 cert0867

theorem cert0869 : band (children 9 128 240 2 4 3) 33 18=true := join_bands (children 9 128 240 2 4 3) 33 4 14 cert0857 cert0868

theorem cert0870 : band (children 9 128 240 2 4 3) 0 51=true := join_bands (children 9 128 240 2 4 3) 0 33 18 cert0848 cert0869

theorem cert0874 : band (children 9 128 240 1 72057594037927940 57) 0 41=true := join_bands (children 9 128 240 1 72057594037927940 57) 0 25 16 cert0872 cert0873

theorem cert0875 : W51.ForcedSparseSeed.check 9 128 240 2 72057594037927940 57=true := grow 9 128 240 1 72057594037927940 57 97 (by decide +kernel) cert0874

theorem cert0876 : band (children 9 128 240 2 4 3) 53 1=true := single (children 9 128 240 2 4 3) 53 cert0875

theorem cert0877 : band (children 9 128 240 2 4 3) 51 3=true := join_bands (children 9 128 240 2 4 3) 51 2 1 cert0871 cert0876

theorem cert0879 : band (children 9 128 240 2 4 3) 51 11=true := join_bands (children 9 128 240 2 4 3) 51 3 8 cert0877 cert0878

theorem cert0883 : band (children 9 128 240 1 147573952589676412932 68) 0 42=true := join_bands (children 9 128 240 1 147573952589676412932 68) 0 22 20 cert0881 cert0882

theorem cert0886 : band (children 9 128 240 1 147573952589676412932 68) 42 33=true := join_bands (children 9 128 240 1 147573952589676412932 68) 42 22 11 cert0884 cert0885

theorem cert0887 : band (children 9 128 240 1 147573952589676412932 68) 0 75=true := join_bands (children 9 128 240 1 147573952589676412932 68) 0 42 33 cert0883 cert0886

theorem cert0888 : W51.ForcedSparseSeed.check 9 128 240 2 147573952589676412932 68=true := grow 9 128 240 1 147573952589676412932 68 142 (by decide +kernel) cert0887

theorem cert0889 : band (children 9 128 240 2 4 3) 64 1=true := single (children 9 128 240 2 4 3) 64 cert0888

theorem cert0890 : band (children 9 128 240 2 4 3) 62 3=true := join_bands (children 9 128 240 2 4 3) 62 2 1 cert0880 cert0889

theorem cert0891 : band (children 9 128 240 2 4 3) 51 14=true := join_bands (children 9 128 240 2 4 3) 51 11 3 cert0879 cert0890

theorem cert0894 : band (children 9 128 240 2 4 3) 65 5=true := join_bands (children 9 128 240 2 4 3) 65 4 1 cert0892 cert0893

theorem cert0896 : band (children 9 128 240 2 4 3) 65 6=true := join_bands (children 9 128 240 2 4 3) 65 5 1 cert0894 cert0895

theorem cert0899 : band (children 9 128 240 1 18889465931478580854788 75) 0 50=true := join_bands (children 9 128 240 1 18889465931478580854788 75) 0 27 23 cert0897 cert0898

theorem cert0900 : W51.ForcedSparseSeed.check 9 128 240 2 18889465931478580854788 75=true := grow 9 128 240 1 18889465931478580854788 75 124 (by decide +kernel) cert0899

theorem cert0901 : band (children 9 128 240 2 4 3) 71 1=true := single (children 9 128 240 2 4 3) 71 cert0900

theorem cert0902 : band (children 9 128 240 2 4 3) 65 7=true := join_bands (children 9 128 240 2 4 3) 65 6 1 cert0896 cert0901

theorem cert0906 : band (children 9 128 240 1 302231454903657293676548 79) 0 37=true := join_bands (children 9 128 240 1 302231454903657293676548 79) 0 17 20 cert0904 cert0905

theorem cert0907 : W51.ForcedSparseSeed.check 9 128 240 2 302231454903657293676548 79=true := grow 9 128 240 1 302231454903657293676548 79 115 (by decide +kernel) cert0906

theorem cert0908 : band (children 9 128 240 2 4 3) 75 1=true := single (children 9 128 240 2 4 3) 75 cert0907

theorem cert0909 : band (children 9 128 240 2 4 3) 72 4=true := join_bands (children 9 128 240 2 4 3) 72 3 1 cert0903 cert0908

theorem cert0911 : band (children 9 128 240 2 4 3) 72 5=true := join_bands (children 9 128 240 2 4 3) 72 4 1 cert0909 cert0910

theorem cert0912 : band (children 9 128 240 2 4 3) 65 12=true := join_bands (children 9 128 240 2 4 3) 65 7 5 cert0902 cert0911

theorem cert0913 : band (children 9 128 240 2 4 3) 51 26=true := join_bands (children 9 128 240 2 4 3) 51 14 12 cert0891 cert0912

theorem cert0914 : band (children 9 128 240 2 4 3) 0 77=true := join_bands (children 9 128 240 2 4 3) 0 51 26 cert0870 cert0913

theorem cert0915 : W51.ForcedSparseSeed.check 9 128 240 3 4 3=true := grow 9 128 240 2 4 3 79 (by decide +kernel) cert0914

theorem cert0916 : band (children 9 128 240 3 0 0) 2 1=true := single (children 9 128 240 3 0 0) 2 cert0915

theorem cert0917 : band (children 9 128 240 3 0 0) 0 3=true := join_bands (children 9 128 240 3 0 0) 0 2 1 cert0833 cert0916

theorem cert0920 : band (children 9 128 240 2 8 4) 0 8=true := join_bands (children 9 128 240 2 8 4) 0 1 7 cert0918 cert0919

theorem cert0922 : band (children 9 128 240 2 8 4) 0 13=true := join_bands (children 9 128 240 2 8 4) 0 8 5 cert0920 cert0921

theorem cert0923 : W51.ForcedSparseSeed.check 9 128 240 3 8 4=true := grow 9 128 240 2 8 4 16 (by decide +kernel) cert0922

theorem cert0924 : band (children 9 128 240 3 0 0) 3 1=true := single (children 9 128 240 3 0 0) 3 cert0923

theorem cert0927 : band (children 9 128 240 2 16 5) 0 15=true := join_bands (children 9 128 240 2 16 5) 0 7 8 cert0925 cert0926

theorem cert0930 : band (children 9 128 240 2 16 5) 15 13=true := join_bands (children 9 128 240 2 16 5) 15 9 4 cert0928 cert0929

theorem cert0931 : band (children 9 128 240 2 16 5) 0 28=true := join_bands (children 9 128 240 2 16 5) 0 15 13 cert0927 cert0930

theorem cert0934 : band (children 9 128 240 2 16 5) 28 10=true := join_bands (children 9 128 240 2 16 5) 28 6 4 cert0932 cert0933

theorem cert0937 : band (children 9 128 240 2 16 5) 38 7=true := join_bands (children 9 128 240 2 16 5) 38 4 3 cert0935 cert0936

theorem cert0938 : band (children 9 128 240 2 16 5) 28 17=true := join_bands (children 9 128 240 2 16 5) 28 10 7 cert0934 cert0937

theorem cert0939 : band (children 9 128 240 2 16 5) 0 45=true := join_bands (children 9 128 240 2 16 5) 0 28 17 cert0931 cert0938

theorem cert0942 : band (children 9 128 240 2 16 5) 45 2=true := join_bands (children 9 128 240 2 16 5) 45 1 1 cert0940 cert0941

theorem cert0944 : band (children 9 128 240 2 16 5) 45 4=true := join_bands (children 9 128 240 2 16 5) 45 2 2 cert0942 cert0943

theorem cert0947 : band (children 9 128 240 1 18014398509482000 55) 0 43=true := join_bands (children 9 128 240 1 18014398509482000 55) 0 29 14 cert0945 cert0946

theorem cert0948 : W51.ForcedSparseSeed.check 9 128 240 2 18014398509482000 55=true := grow 9 128 240 1 18014398509482000 55 97 (by decide +kernel) cert0947

theorem cert0949 : band (children 9 128 240 2 16 5) 49 1=true := single (children 9 128 240 2 16 5) 49 cert0948

theorem cert0950 : band (children 9 128 240 2 16 5) 45 5=true := join_bands (children 9 128 240 2 16 5) 45 4 1 cert0944 cert0949

theorem cert0953 : band (children 9 128 240 2 16 5) 50 7=true := join_bands (children 9 128 240 2 16 5) 50 5 2 cert0951 cert0952

theorem cert0954 : band (children 9 128 240 2 16 5) 45 12=true := join_bands (children 9 128 240 2 16 5) 45 5 7 cert0950 cert0953

theorem cert0955 : band (children 9 128 240 2 16 5) 0 57=true := join_bands (children 9 128 240 2 16 5) 0 45 12 cert0939 cert0954

theorem cert0956 : W51.ForcedSparseSeed.check 9 128 240 3 16 5=true := grow 9 128 240 2 16 5 61 (by decide +kernel) cert0955

theorem cert0957 : band (children 9 128 240 3 0 0) 4 1=true := single (children 9 128 240 3 0 0) 4 cert0956

theorem cert0958 : band (children 9 128 240 3 0 0) 3 2=true := join_bands (children 9 128 240 3 0 0) 3 1 1 cert0924 cert0957

theorem cert0962 : band (children 9 128 240 2 64 7) 0 18=true := join_bands (children 9 128 240 2 64 7) 0 14 4 cert0960 cert0961

theorem cert0964 : band (children 9 128 240 2 64 7) 0 24=true := join_bands (children 9 128 240 2 64 7) 0 18 6 cert0962 cert0963

theorem cert0967 : band (children 9 128 240 2 64 7) 24 7=true := join_bands (children 9 128 240 2 64 7) 24 6 1 cert0965 cert0966

theorem cert0970 : band (children 9 128 240 2 64 7) 31 6=true := join_bands (children 9 128 240 2 64 7) 31 3 3 cert0968 cert0969

theorem cert0971 : band (children 9 128 240 2 64 7) 24 13=true := join_bands (children 9 128 240 2 64 7) 24 7 6 cert0967 cert0970

theorem cert0972 : band (children 9 128 240 2 64 7) 0 37=true := join_bands (children 9 128 240 2 64 7) 0 24 13 cert0964 cert0971

theorem cert0973 : W51.ForcedSparseSeed.check 9 128 240 3 64 7=true := grow 9 128 240 2 64 7 43 (by decide +kernel) cert0972

theorem cert0974 : band (children 9 128 240 3 0 0) 6 1=true := single (children 9 128 240 3 0 0) 6 cert0973

theorem cert0975 : band (children 9 128 240 3 0 0) 5 2=true := join_bands (children 9 128 240 3 0 0) 5 1 1 cert0959 cert0974

theorem cert0977 : band (children 9 128 240 3 0 0) 5 3=true := join_bands (children 9 128 240 3 0 0) 5 2 1 cert0975 cert0976

theorem cert0978 : band (children 9 128 240 3 0 0) 3 5=true := join_bands (children 9 128 240 3 0 0) 3 2 3 cert0958 cert0977

theorem cert0979 : band (children 9 128 240 3 0 0) 0 8=true := join_bands (children 9 128 240 3 0 0) 0 3 5 cert0917 cert0978

theorem cert0980 : W51.ForcedSparseSeed.check 9 128 240 4 0 0=true := grow 9 128 240 3 0 0 7 (by decide +kernel) cert0979

theorem cert0981 : band (roots 9 240) 128 1=true := single (roots 9 240) 128 cert0980

theorem cert0982 : band (roots 9 240) 71 58=true := join_bands (roots 9 240) 71 57 1 cert0812 cert0981

theorem cert0985 : band (roots 9 240) 129 7=true := join_bands (roots 9 240) 129 2 5 cert0983 cert0984

theorem cert0989 : band (children 9 136 240 2 4 3) 0 46=true := join_bands (children 9 136 240 2 4 3) 0 26 20 cert0987 cert0988

theorem cert0990 : W51.ForcedSparseSeed.check 9 136 240 3 4 3=true := grow 9 136 240 2 4 3 48 (by decide +kernel) cert0989

theorem cert0991 : band (children 9 136 240 3 0 0) 2 1=true := single (children 9 136 240 3 0 0) 2 cert0990

theorem cert0992 : band (children 9 136 240 3 0 0) 0 3=true := join_bands (children 9 136 240 3 0 0) 0 2 1 cert0986 cert0991

theorem cert0994 : band (children 9 136 240 3 0 0) 0 4=true := join_bands (children 9 136 240 3 0 0) 0 3 1 cert0992 cert0993

theorem cert0995 : W51.ForcedSparseSeed.check 9 136 240 4 0 0=true := grow 9 136 240 3 0 0 3 (by decide +kernel) cert0994

theorem cert0996 : band (roots 9 240) 136 1=true := single (roots 9 240) 136 cert0995

theorem cert0997 : band (roots 9 240) 129 8=true := join_bands (roots 9 240) 129 7 1 cert0985 cert0996

theorem cert0999 : band (roots 9 240) 129 14=true := join_bands (roots 9 240) 129 8 6 cert0997 cert0998

theorem cert1002 : band (roots 9 240) 143 17=true := join_bands (roots 9 240) 143 5 12 cert1000 cert1001

theorem cert1006 : band (children 9 160 240 2 16 5) 0 41=true := join_bands (children 9 160 240 2 16 5) 0 24 17 cert1004 cert1005

theorem cert1008 : band (children 9 160 240 2 16 5) 0 57=true := join_bands (children 9 160 240 2 16 5) 0 41 16 cert1006 cert1007

theorem cert1009 : W51.ForcedSparseSeed.check 9 160 240 3 16 5=true := grow 9 160 240 2 16 5 61 (by decide +kernel) cert1008

theorem cert1010 : band (children 9 160 240 3 0 0) 4 1=true := single (children 9 160 240 3 0 0) 4 cert1009

theorem cert1011 : band (children 9 160 240 3 0 0) 0 5=true := join_bands (children 9 160 240 3 0 0) 0 4 1 cert1003 cert1010

theorem cert1013 : band (children 9 160 240 3 0 0) 0 6=true := join_bands (children 9 160 240 3 0 0) 0 5 1 cert1011 cert1012

theorem cert1014 : W51.ForcedSparseSeed.check 9 160 240 4 0 0=true := grow 9 160 240 3 0 0 5 (by decide +kernel) cert1013

theorem cert1015 : band (roots 9 240) 160 1=true := single (roots 9 240) 160 cert1014

theorem cert1016 : band (roots 9 240) 143 18=true := join_bands (roots 9 240) 143 17 1 cert1002 cert1015

theorem cert1017 : band (roots 9 240) 129 32=true := join_bands (roots 9 240) 129 14 18 cert0999 cert1016

theorem cert1021 : band (children 9 192 240 2 1 1) 0 43=true := join_bands (children 9 192 240 2 1 1) 0 28 15 cert1019 cert1020

theorem cert1022 : W51.ForcedSparseSeed.check 9 192 240 3 1 1=true := grow 9 192 240 2 1 1 43 (by decide +kernel) cert1021

theorem cert1023 : band (children 9 192 240 3 0 0) 0 1=true := single (children 9 192 240 3 0 0) 0 cert1022

theorem cert1026 : band (children 9 192 240 3 0 0) 1 5=true := join_bands (children 9 192 240 3 0 0) 1 4 1 cert1024 cert1025

theorem cert1027 : band (children 9 192 240 3 0 0) 0 6=true := join_bands (children 9 192 240 3 0 0) 0 1 5 cert1023 cert1026

theorem cert1030 : band (children 9 192 240 3 0 0) 6 6=true := join_bands (children 9 192 240 3 0 0) 6 4 2 cert1028 cert1029

theorem cert1032 : band (children 9 192 240 3 0 0) 6 10=true := join_bands (children 9 192 240 3 0 0) 6 6 4 cert1030 cert1031

theorem cert1033 : band (children 9 192 240 3 0 0) 0 16=true := join_bands (children 9 192 240 3 0 0) 0 6 10 cert1027 cert1032

theorem cert1034 : W51.ForcedSparseSeed.check 9 192 240 4 0 0=true := grow 9 192 240 3 0 0 15 (by decide +kernel) cert1033

theorem cert1035 : band (roots 9 240) 192 1=true := single (roots 9 240) 192 cert1034

theorem cert1036 : band (roots 9 240) 161 32=true := join_bands (roots 9 240) 161 31 1 cert1018 cert1035

theorem cert1039 : band (roots 9 240) 193 24=true := join_bands (roots 9 240) 193 8 16 cert1037 cert1038

theorem cert1041 : band (roots 9 240) 193 57=true := join_bands (roots 9 240) 193 24 33 cert1039 cert1040

theorem cert1042 : band (roots 9 240) 161 89=true := join_bands (roots 9 240) 161 32 57 cert1036 cert1041

theorem cert1043 : band (roots 9 240) 129 121=true := join_bands (roots 9 240) 129 32 89 cert1017 cert1042

theorem cert1047 : band (children 9 256 240 1 3 2) 0 79=true := join_bands (children 9 256 240 1 3 2) 0 40 39 cert1045 cert1046

theorem cert1048 : W51.ForcedSparseSeed.check 9 256 240 2 3 2=true := grow 9 256 240 1 3 2 80 (by decide +kernel) cert1047

theorem cert1049 : band (children 9 256 240 2 1 1) 0 1=true := single (children 9 256 240 2 1 1) 0 cert1048

theorem cert1051 : band (children 9 256 240 2 1 1) 0 3=true := join_bands (children 9 256 240 2 1 1) 0 1 2 cert1049 cert1050

theorem cert1053 : band (children 9 256 240 2 1 1) 0 9=true := join_bands (children 9 256 240 2 1 1) 0 3 6 cert1051 cert1052

theorem cert1057 : band (children 9 256 240 1 65537 17) 0 64=true := join_bands (children 9 256 240 1 65537 17) 0 48 16 cert1055 cert1056

theorem cert1058 : W51.ForcedSparseSeed.check 9 256 240 2 65537 17=true := grow 9 256 240 1 65537 17 80 (by decide +kernel) cert1057

theorem cert1059 : band (children 9 256 240 2 1 1) 15 1=true := single (children 9 256 240 2 1 1) 15 cert1058

theorem cert1060 : band (children 9 256 240 2 1 1) 9 7=true := join_bands (children 9 256 240 2 1 1) 9 6 1 cert1054 cert1059

theorem cert1062 : band (children 9 256 240 2 1 1) 9 8=true := join_bands (children 9 256 240 2 1 1) 9 7 1 cert1060 cert1061

theorem cert1063 : band (children 9 256 240 2 1 1) 0 17=true := join_bands (children 9 256 240 2 1 1) 0 9 8 cert1053 cert1062

theorem cert1064 : W51.ForcedSparseSeed.check 9 256 240 3 1 1=true := grow 9 256 240 2 1 1 17 (by decide +kernel) cert1063

theorem cert1065 : band (children 9 256 240 3 0 0) 0 1=true := single (children 9 256 240 3 0 0) 0 cert1064

theorem cert1068 : band (children 9 256 240 2 2 2) 0 7=true := join_bands (children 9 256 240 2 2 2) 0 5 2 cert1066 cert1067

theorem cert1069 : W51.ForcedSparseSeed.check 9 256 240 3 2 2=true := grow 9 256 240 2 2 2 8 (by decide +kernel) cert1068

theorem cert1070 : band (children 9 256 240 3 0 0) 1 1=true := single (children 9 256 240 3 0 0) 1 cert1069

theorem cert1072 : band (children 9 256 240 3 0 0) 1 2=true := join_bands (children 9 256 240 3 0 0) 1 1 1 cert1070 cert1071

theorem cert1075 : band (children 9 256 240 3 0 0) 3 2=true := join_bands (children 9 256 240 3 0 0) 3 1 1 cert1073 cert1074

theorem cert1076 : band (children 9 256 240 3 0 0) 1 4=true := join_bands (children 9 256 240 3 0 0) 1 2 2 cert1072 cert1075

theorem cert1077 : band (children 9 256 240 3 0 0) 0 5=true := join_bands (children 9 256 240 3 0 0) 0 1 4 cert1065 cert1076

theorem cert1080 : band (children 9 256 240 2 32 6) 0 13=true := join_bands (children 9 256 240 2 32 6) 0 10 3 cert1078 cert1079

theorem cert1082 : band (children 9 256 240 2 32 6) 0 21=true := join_bands (children 9 256 240 2 32 6) 0 13 8 cert1080 cert1081

theorem cert1083 : W51.ForcedSparseSeed.check 9 256 240 3 32 6=true := grow 9 256 240 2 32 6 26 (by decide +kernel) cert1082

theorem cert1084 : band (children 9 256 240 3 0 0) 5 1=true := single (children 9 256 240 3 0 0) 5 cert1083

theorem cert1086 : band (children 9 256 240 3 0 0) 5 3=true := join_bands (children 9 256 240 3 0 0) 5 1 2 cert1084 cert1085

theorem cert1089 : band (children 9 256 240 2 256 9) 0 10=true := join_bands (children 9 256 240 2 256 9) 0 5 5 cert1087 cert1088

theorem cert1092 : band (children 9 256 240 2 256 9) 10 2=true := join_bands (children 9 256 240 2 256 9) 10 1 1 cert1090 cert1091

theorem cert1093 : band (children 9 256 240 2 256 9) 0 12=true := join_bands (children 9 256 240 2 256 9) 0 10 2 cert1089 cert1092

theorem cert1096 : band (children 9 256 240 2 256 9) 12 6=true := join_bands (children 9 256 240 2 256 9) 12 5 1 cert1094 cert1095

theorem cert1097 : band (children 9 256 240 2 256 9) 0 18=true := join_bands (children 9 256 240 2 256 9) 0 12 6 cert1093 cert1096

theorem cert1098 : W51.ForcedSparseSeed.check 9 256 240 3 256 9=true := grow 9 256 240 2 256 9 26 (by decide +kernel) cert1097

theorem cert1099 : band (children 9 256 240 3 0 0) 8 1=true := single (children 9 256 240 3 0 0) 8 cert1098

theorem cert1100 : band (children 9 256 240 3 0 0) 5 4=true := join_bands (children 9 256 240 3 0 0) 5 3 1 cert1086 cert1099

theorem cert1101 : band (children 9 256 240 3 0 0) 0 9=true := join_bands (children 9 256 240 3 0 0) 0 5 4 cert1077 cert1100

theorem cert1102 : W51.ForcedSparseSeed.check 9 256 240 4 0 0=true := grow 9 256 240 3 0 0 8 (by decide +kernel) cert1101

theorem cert1103 : band (roots 9 240) 256 1=true := single (roots 9 240) 256 cert1102

theorem cert1104 : band (roots 9 240) 250 7=true := join_bands (roots 9 240) 250 6 1 cert1044 cert1103

theorem cert1105 : band (roots 9 240) 129 128=true := join_bands (roots 9 240) 129 121 7 cert1043 cert1104

theorem cert1108 : band (roots 9 240) 257 4=true := join_bands (roots 9 240) 257 3 1 cert1106 cert1107

theorem cert1110 : band (roots 9 240) 257 8=true := join_bands (roots 9 240) 257 4 4 cert1108 cert1109

theorem cert1113 : band (roots 9 240) 265 8=true := join_bands (roots 9 240) 265 7 1 cert1111 cert1112

theorem cert1114 : band (roots 9 240) 257 16=true := join_bands (roots 9 240) 257 8 8 cert1110 cert1113

theorem cert1117 : band (roots 9 240) 273 16=true := join_bands (roots 9 240) 273 12 4 cert1115 cert1116

theorem cert1119 : band (roots 9 240) 273 22=true := join_bands (roots 9 240) 273 16 6 cert1117 cert1118

theorem cert1122 : band (roots 9 240) 295 26=true := join_bands (roots 9 240) 295 23 3 cert1120 cert1121

theorem cert1124 : band (roots 9 240) 295 29=true := join_bands (roots 9 240) 295 26 3 cert1122 cert1123

theorem cert1125 : band (roots 9 240) 273 51=true := join_bands (roots 9 240) 273 22 29 cert1119 cert1124

theorem cert1126 : band (roots 9 240) 257 67=true := join_bands (roots 9 240) 257 16 51 cert1114 cert1125

theorem cert1129 : band (roots 9 240) 324 60=true := join_bands (roots 9 240) 324 29 31 cert1127 cert1128

theorem cert1132 : band (children 9 384 240 3 0 0) 0 14=true := join_bands (children 9 384 240 3 0 0) 0 11 3 cert1130 cert1131

theorem cert1134 : band (children 9 384 240 3 0 0) 0 17=true := join_bands (children 9 384 240 3 0 0) 0 14 3 cert1132 cert1133

theorem cert1135 : W51.ForcedSparseSeed.check 9 384 240 4 0 0=true := grow 9 384 240 3 0 0 16 (by decide +kernel) cert1134

theorem cert1136 : band (roots 9 240) 384 1=true := single (roots 9 240) 384 cert1135

theorem cert1137 : band (roots 9 240) 324 61=true := join_bands (roots 9 240) 324 60 1 cert1129 cert1136

theorem cert1140 : band (roots 9 240) 385 36=true := join_bands (roots 9 240) 385 12 24 cert1138 cert1139

theorem cert1143 : band (roots 9 240) 421 91=true := join_bands (roots 9 240) 421 30 61 cert1141 cert1142

theorem cert1144 : band (roots 9 240) 385 127=true := join_bands (roots 9 240) 385 36 91 cert1140 cert1143

theorem cert1145 : band (roots 9 240) 324 188=true := join_bands (roots 9 240) 324 61 127 cert1137 cert1144

theorem cert1146 : band (roots 9 240) 257 255=true := join_bands (roots 9 240) 257 67 188 cert1126 cert1145

theorem cert1147 : band (roots 9 240) 129 383=true := join_bands (roots 9 240) 129 128 255 cert1105 cert1146

theorem cert1148 : band (roots 9 240) 71 441=true := join_bands (roots 9 240) 71 58 383 cert0982 cert1147

theorem cert1149 : band (roots 9 240) 1 511=true := join_bands (roots 9 240) 1 70 441 cert0795 cert1148

theorem period1 : band (roots 1 10) 1 1=true := cert0001

theorem period2 : band (roots 2 34) 1 3=true := cert0002

theorem period3 : band (roots 3 38) 1 7=true := cert0003

theorem period4 : band (roots 4 77) 1 15=true := cert0006

theorem period5 : band (roots 5 103) 1 31=true := cert0017

theorem period6 : band (roots 6 128) 1 63=true := cert0054

theorem period7 : band (roots 7 157) 1 127=true := cert0165

theorem period8 : band (roots 8 196) 1 255=true := cert0412

theorem period9 : band (roots 9 240) 1 511=true := cert1149

#print axioms period1
#print axioms period2
#print axioms period3
#print axioms period4
#print axioms period5
#print axioms period6
#print axioms period7
#print axioms period8
#print axioms period9
end W51.SparseFour
