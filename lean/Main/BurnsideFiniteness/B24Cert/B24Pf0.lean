import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p0 : (c0 a b) * TCGen.eval a b TCGen.a = (c1 a b) := rfl
theorem p1 : (c1 a b) * TCGen.eval a b TCGen.A = (c0 a b) := tc_inv a b (p0 a b)
theorem p2 : (c1 a b) * TCGen.eval a b TCGen.a = (c2 a b) := rfl
theorem p3 : (c2 a b) * TCGen.eval a b TCGen.A = (c1 a b) := tc_inv a b (p2 a b)
theorem p4 : (c2 a b) * TCGen.eval a b TCGen.a = (c3 a b) := rfl
theorem p5 : (c3 a b) * TCGen.eval a b TCGen.A = (c2 a b) := tc_inv a b (p4 a b)
theorem p6 : (c3 a b) * TCGen.eval a b TCGen.a = (c0 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p2 a b)) (p4 a b)) (path_nil a b (c0 a b)) rfl
theorem p7 : (c0 a b) * TCGen.eval a b TCGen.A = (c3 a b) := tc_inv a b (p6 a b)
theorem p8 : (c0 a b) * TCGen.eval a b TCGen.b = (c4 a b) := rfl
theorem p9 : (c4 a b) * TCGen.eval a b TCGen.B = (c0 a b) := tc_inv a b (p8 a b)
theorem p10 : (c4 a b) * TCGen.eval a b TCGen.b = (c5 a b) := rfl
theorem p11 : (c5 a b) * TCGen.eval a b TCGen.B = (c4 a b) := tc_inv a b (p10 a b)
theorem p12 : (c5 a b) * TCGen.eval a b TCGen.b = (c6 a b) := rfl
theorem p13 : (c6 a b) * TCGen.eval a b TCGen.B = (c5 a b) := tc_inv a b (p12 a b)
theorem p14 : (c6 a b) * TCGen.eval a b TCGen.b = (c0 a b) := tc_ded a b [TCGen.b, TCGen.b, TCGen.b] [] [TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p8 a b)) (p10 a b)) (p12 a b)) (path_nil a b (c0 a b)) rfl
theorem p15 : (c0 a b) * TCGen.eval a b TCGen.B = (c6 a b) := tc_inv a b (p14 a b)
theorem p16 : (c1 a b) * TCGen.eval a b TCGen.b = (c7 a b) := rfl
theorem p17 : (c7 a b) * TCGen.eval a b TCGen.B = (c1 a b) := tc_inv a b (p16 a b)
theorem p18 : (c7 a b) * TCGen.eval a b TCGen.a = (c8 a b) := rfl
theorem p19 : (c8 a b) * TCGen.eval a b TCGen.A = (c7 a b) := tc_inv a b (p18 a b)
theorem p20 : (c8 a b) * TCGen.eval a b TCGen.b = (c9 a b) := rfl
theorem p21 : (c9 a b) * TCGen.eval a b TCGen.B = (c8 a b) := tc_inv a b (p20 a b)
theorem p22 : (c9 a b) * TCGen.eval a b TCGen.a = (c10 a b) := rfl
theorem p23 : (c10 a b) * TCGen.eval a b TCGen.A = (c9 a b) := tc_inv a b (p22 a b)
theorem p24 : (c10 a b) * TCGen.eval a b TCGen.b = (c11 a b) := rfl
theorem p25 : (c11 a b) * TCGen.eval a b TCGen.B = (c10 a b) := tc_inv a b (p24 a b)
theorem p26 : (c11 a b) * TCGen.eval a b TCGen.a = (c6 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p16 a b)) (p18 a b)) (p20 a b)) (p22 a b)) (p24 a b)) (path_step a b (path_nil a b (c0 a b)) (p15 a b)) rfl
theorem p27 : (c6 a b) * TCGen.eval a b TCGen.A = (c11 a b) := tc_inv a b (p26 a b)
theorem p28 : (c1 a b) * TCGen.eval a b TCGen.B = (c12 a b) := rfl
theorem p29 : (c12 a b) * TCGen.eval a b TCGen.b = (c1 a b) := tc_inv a b (p28 a b)
theorem p30 : (c12 a b) * TCGen.eval a b TCGen.a = (c13 a b) := rfl
theorem p31 : (c13 a b) * TCGen.eval a b TCGen.A = (c12 a b) := tc_inv a b (p30 a b)
theorem p32 : (c13 a b) * TCGen.eval a b TCGen.B = (c14 a b) := rfl
theorem p33 : (c14 a b) * TCGen.eval a b TCGen.b = (c13 a b) := tc_inv a b (p32 a b)
theorem p34 : (c14 a b) * TCGen.eval a b TCGen.a = (c15 a b) := rfl
theorem p35 : (c15 a b) * TCGen.eval a b TCGen.A = (c14 a b) := tc_inv a b (p34 a b)
theorem p36 : (c15 a b) * TCGen.eval a b TCGen.B = (c16 a b) := rfl
theorem p37 : (c16 a b) * TCGen.eval a b TCGen.b = (c15 a b) := tc_inv a b (p36 a b)
theorem p38 : (c16 a b) * TCGen.eval a b TCGen.a = (c4 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p28 a b)) (p30 a b)) (p32 a b)) (p34 a b)) (p36 a b)) (path_step a b (path_nil a b (c0 a b)) (p8 a b)) rfl
theorem p39 : (c4 a b) * TCGen.eval a b TCGen.A = (c16 a b) := tc_inv a b (p38 a b)
theorem p40 : (c2 a b) * TCGen.eval a b TCGen.b = (c17 a b) := rfl
theorem p41 : (c17 a b) * TCGen.eval a b TCGen.B = (c2 a b) := tc_inv a b (p40 a b)
theorem p42 : (c17 a b) * TCGen.eval a b TCGen.a = (c18 a b) := rfl
theorem p43 : (c18 a b) * TCGen.eval a b TCGen.A = (c17 a b) := tc_inv a b (p42 a b)
theorem p44 : (c18 a b) * TCGen.eval a b TCGen.a = (c19 a b) := rfl
theorem p45 : (c19 a b) * TCGen.eval a b TCGen.A = (c18 a b) := tc_inv a b (p44 a b)
theorem p46 : (c19 a b) * TCGen.eval a b TCGen.b = (c20 a b) := rfl
theorem p47 : (c20 a b) * TCGen.eval a b TCGen.B = (c19 a b) := tc_inv a b (p46 a b)
theorem p48 : (c20 a b) * TCGen.eval a b TCGen.a = (c21 a b) := rfl
theorem p49 : (c21 a b) * TCGen.eval a b TCGen.A = (c20 a b) := tc_inv a b (p48 a b)
theorem p50 : (c21 a b) * TCGen.eval a b TCGen.a = (c22 a b) := rfl
theorem p51 : (c22 a b) * TCGen.eval a b TCGen.A = (c21 a b) := tc_inv a b (p50 a b)
theorem p52 : (c22 a b) * TCGen.eval a b TCGen.b = (c23 a b) := rfl
theorem p53 : (c23 a b) * TCGen.eval a b TCGen.B = (c22 a b) := tc_inv a b (p52 a b)
theorem p54 : (c23 a b) * TCGen.eval a b TCGen.a = (c11 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p2 a b)) (p40 a b)) (p42 a b)) (p44 a b)) (p46 a b)) (p48 a b)) (p50 a b)) (p52 a b)) (path_step a b (path_step a b (path_nil a b (c0 a b)) (p15 a b)) (p27 a b)) rfl
theorem p55 : (c11 a b) * TCGen.eval a b TCGen.A = (c23 a b) := tc_inv a b (p54 a b)
theorem p56 : (c2 a b) * TCGen.eval a b TCGen.B = (c24 a b) := rfl
theorem p57 : (c24 a b) * TCGen.eval a b TCGen.b = (c2 a b) := tc_inv a b (p56 a b)
theorem p58 : (c24 a b) * TCGen.eval a b TCGen.a = (c25 a b) := rfl
theorem p59 : (c25 a b) * TCGen.eval a b TCGen.A = (c24 a b) := tc_inv a b (p58 a b)
theorem p60 : (c25 a b) * TCGen.eval a b TCGen.a = (c26 a b) := rfl
theorem p61 : (c26 a b) * TCGen.eval a b TCGen.A = (c25 a b) := tc_inv a b (p60 a b)
theorem p62 : (c26 a b) * TCGen.eval a b TCGen.B = (c27 a b) := rfl
theorem p63 : (c27 a b) * TCGen.eval a b TCGen.b = (c26 a b) := tc_inv a b (p62 a b)
theorem p64 : (c27 a b) * TCGen.eval a b TCGen.a = (c28 a b) := rfl
theorem p65 : (c28 a b) * TCGen.eval a b TCGen.A = (c27 a b) := tc_inv a b (p64 a b)
theorem p66 : (c28 a b) * TCGen.eval a b TCGen.a = (c29 a b) := rfl
theorem p67 : (c29 a b) * TCGen.eval a b TCGen.A = (c28 a b) := tc_inv a b (p66 a b)
theorem p68 : (c29 a b) * TCGen.eval a b TCGen.B = (c30 a b) := rfl
theorem p69 : (c30 a b) * TCGen.eval a b TCGen.b = (c29 a b) := tc_inv a b (p68 a b)
theorem p70 : (c30 a b) * TCGen.eval a b TCGen.a = (c16 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p2 a b)) (p56 a b)) (p58 a b)) (p60 a b)) (p62 a b)) (p64 a b)) (p66 a b)) (p68 a b)) (path_step a b (path_step a b (path_nil a b (c0 a b)) (p8 a b)) (p39 a b)) rfl
theorem p71 : (c16 a b) * TCGen.eval a b TCGen.A = (c30 a b) := tc_inv a b (p70 a b)
theorem p72 : (c7 a b) * TCGen.eval a b TCGen.A = (c31 a b) := rfl
theorem p73 : (c31 a b) * TCGen.eval a b TCGen.a = (c7 a b) := tc_inv a b (p72 a b)
theorem p74 : (c7 a b) * TCGen.eval a b TCGen.b = (c32 a b) := rfl
theorem p75 : (c32 a b) * TCGen.eval a b TCGen.B = (c7 a b) := tc_inv a b (p74 a b)
theorem p76 : (c32 a b) * TCGen.eval a b TCGen.A = (c33 a b) := rfl
theorem p77 : (c33 a b) * TCGen.eval a b TCGen.a = (c32 a b) := tc_inv a b (p76 a b)
theorem p78 : (c32 a b) * TCGen.eval a b TCGen.b = (c34 a b) := rfl
theorem p79 : (c34 a b) * TCGen.eval a b TCGen.B = (c32 a b) := tc_inv a b (p78 a b)
theorem p80 : (c34 a b) * TCGen.eval a b TCGen.A = (c35 a b) := rfl
theorem p81 : (c35 a b) * TCGen.eval a b TCGen.a = (c34 a b) := tc_inv a b (p80 a b)
theorem p82 : (c35 a b) * TCGen.eval a b TCGen.a = (c12 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p16 a b)) (p72 a b)) (p73 a b)) (p74 a b)) (p76 a b)) (p77 a b)) (p78 a b)) (p80 a b)) (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p28 a b)) rfl
theorem p83 : (c34 a b) = (c12 a b) := tc_col a b rfl (p81 a b) (p82 a b)
theorem p84 : (c12 a b) = (c34 a b) := tc_sym (p83 a b)
theorem p85 : (c34 a b) = (c12 a b) := tc_sym (p84 a b)
theorem p86 : (c12 a b) = (c34 a b) := tc_sym (p85 a b)
theorem p87 : (c12 a b) * TCGen.eval a b TCGen.A = (c35 a b) := tc_cong a b (p86 a b) (p80 a b) rfl
theorem p88 : (c35 a b) * TCGen.eval a b TCGen.a = (c12 a b) := tc_inv a b (p87 a b)
theorem p89 : (c12 a b) = (c34 a b) := tc_sym (p85 a b)
theorem p90 : (c12 a b) * TCGen.eval a b TCGen.B = (c32 a b) := tc_cong a b (p89 a b) (p79 a b) rfl
theorem p91 : (c32 a b) * TCGen.eval a b TCGen.b = (c12 a b) := tc_inv a b (p90 a b)
theorem p92 : (c32 a b) * TCGen.eval a b TCGen.a = (c36 a b) := rfl
theorem p93 : (c36 a b) * TCGen.eval a b TCGen.A = (c32 a b) := tc_inv a b (p92 a b)
theorem p94 : (c36 a b) * TCGen.eval a b TCGen.b = (c37 a b) := rfl
theorem p95 : (c37 a b) * TCGen.eval a b TCGen.B = (c36 a b) := tc_inv a b (p94 a b)
theorem p96 : (c37 a b) * TCGen.eval a b TCGen.b = (c38 a b) := rfl
theorem p97 : (c38 a b) * TCGen.eval a b TCGen.B = (c37 a b) := tc_inv a b (p96 a b)
theorem p98 : (c38 a b) * TCGen.eval a b TCGen.a = (c39 a b) := rfl
theorem p99 : (c39 a b) * TCGen.eval a b TCGen.A = (c38 a b) := tc_inv a b (p98 a b)
theorem p100 : (c39 a b) * TCGen.eval a b TCGen.b = (c40 a b) := rfl
theorem p101 : (c40 a b) * TCGen.eval a b TCGen.B = (c39 a b) := tc_inv a b (p100 a b)
theorem p102 : (c40 a b) * TCGen.eval a b TCGen.b = (c41 a b) := rfl
theorem p103 : (c41 a b) * TCGen.eval a b TCGen.B = (c40 a b) := tc_inv a b (p102 a b)
theorem p104 : (c41 a b) * TCGen.eval a b TCGen.a = (c5 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p16 a b)) (p74 a b)) (p92 a b)) (p94 a b)) (p96 a b)) (p98 a b)) (p100 a b)) (p102 a b)) (path_step a b (path_step a b (path_nil a b (c0 a b)) (p15 a b)) (p13 a b)) rfl
theorem p105 : (c5 a b) * TCGen.eval a b TCGen.A = (c41 a b) := tc_inv a b (p104 a b)
theorem p106 : (c36 a b) * TCGen.eval a b TCGen.B = (c42 a b) := rfl
theorem p107 : (c42 a b) * TCGen.eval a b TCGen.b = (c36 a b) := tc_inv a b (p106 a b)
theorem p108 : (c42 a b) * TCGen.eval a b TCGen.B = (c43 a b) := rfl
theorem p109 : (c43 a b) * TCGen.eval a b TCGen.b = (c42 a b) := tc_inv a b (p108 a b)
theorem p110 : (c43 a b) * TCGen.eval a b TCGen.a = (c44 a b) := rfl
theorem p112 : (c44 a b) * TCGen.eval a b TCGen.B = (c45 a b) := rfl
theorem p113 : (c45 a b) * TCGen.eval a b TCGen.b = (c44 a b) := tc_inv a b (p112 a b)
theorem p114 : (c45 a b) * TCGen.eval a b TCGen.B = (c41 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p28 a b)) (p90 a b)) (p92 a b)) (p106 a b)) (p108 a b)) (p110 a b)) (p112 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p8 a b)) (p10 a b)) (p105 a b)) rfl
theorem p115 : (c41 a b) * TCGen.eval a b TCGen.b = (c45 a b) := tc_inv a b (p114 a b)
theorem p116 : (c4 a b) * TCGen.eval a b TCGen.a = (c46 a b) := rfl
theorem p117 : (c46 a b) * TCGen.eval a b TCGen.A = (c4 a b) := tc_inv a b (p116 a b)
theorem p118 : (c5 a b) * TCGen.eval a b TCGen.a = (c47 a b) := rfl
theorem p119 : (c47 a b) * TCGen.eval a b TCGen.A = (c5 a b) := tc_inv a b (p118 a b)
theorem p120 : (c6 a b) * TCGen.eval a b TCGen.a = (c48 a b) := rfl
theorem p121 : (c48 a b) * TCGen.eval a b TCGen.A = (c6 a b) := tc_inv a b (p120 a b)
theorem p123 : (c3 a b) * TCGen.eval a b TCGen.B = (c49 a b) := rfl
theorem p124 : (c49 a b) * TCGen.eval a b TCGen.b = (c3 a b) := tc_inv a b (p123 a b)
theorem p126 : (c3 a b) * TCGen.eval a b TCGen.b = (c50 a b) := rfl
theorem p127 : (c50 a b) * TCGen.eval a b TCGen.B = (c3 a b) := tc_inv a b (p126 a b)
theorem p129 : (c50 a b) * TCGen.eval a b TCGen.a = (c51 a b) := rfl
theorem p130 : (c51 a b) * TCGen.eval a b TCGen.A = (c50 a b) := tc_inv a b (p129 a b)
theorem p131 : (c51 a b) * TCGen.eval a b TCGen.a = (c52 a b) := rfl
theorem p132 : (c52 a b) * TCGen.eval a b TCGen.A = (c51 a b) := tc_inv a b (p131 a b)
theorem p133 : (c52 a b) * TCGen.eval a b TCGen.a = (c53 a b) := rfl
theorem p134 : (c53 a b) * TCGen.eval a b TCGen.A = (c52 a b) := tc_inv a b (p133 a b)
theorem p135 : (c53 a b) * TCGen.eval a b TCGen.b = (c54 a b) := rfl
theorem p136 : (c54 a b) * TCGen.eval a b TCGen.B = (c53 a b) := tc_inv a b (p135 a b)
theorem p137 : (c54 a b) * TCGen.eval a b TCGen.a = (c55 a b) := rfl
theorem p138 : (c55 a b) * TCGen.eval a b TCGen.A = (c54 a b) := tc_inv a b (p137 a b)
theorem p139 : (c55 a b) * TCGen.eval a b TCGen.a = (c56 a b) := rfl
theorem p140 : (c56 a b) * TCGen.eval a b TCGen.A = (c55 a b) := tc_inv a b (p139 a b)
theorem p141 : (c56 a b) * TCGen.eval a b TCGen.a = (c57 a b) := rfl
theorem p142 : (c57 a b) * TCGen.eval a b TCGen.A = (c56 a b) := tc_inv a b (p141 a b)
theorem p143 : (c57 a b) * TCGen.eval a b TCGen.b = (c58 a b) := rfl
theorem p144 : (c58 a b) * TCGen.eval a b TCGen.B = (c57 a b) := tc_inv a b (p143 a b)
theorem p145 : (c58 a b) * TCGen.eval a b TCGen.a = (c23 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p2 a b)) (p4 a b)) (p126 a b)) (p129 a b)) (p131 a b)) (p133 a b)) (p135 a b)) (p137 a b)) (p139 a b)) (p141 a b)) (p143 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p15 a b)) (p27 a b)) (p55 a b)) rfl
theorem p146 : (c23 a b) * TCGen.eval a b TCGen.A = (c58 a b) := tc_inv a b (p145 a b)
theorem p147 : (c49 a b) * TCGen.eval a b TCGen.a = (c59 a b) := rfl
theorem p148 : (c59 a b) * TCGen.eval a b TCGen.A = (c49 a b) := tc_inv a b (p147 a b)
theorem p149 : (c59 a b) * TCGen.eval a b TCGen.a = (c60 a b) := rfl
theorem p150 : (c60 a b) * TCGen.eval a b TCGen.A = (c59 a b) := tc_inv a b (p149 a b)
theorem p151 : (c60 a b) * TCGen.eval a b TCGen.a = (c61 a b) := rfl
theorem p152 : (c61 a b) * TCGen.eval a b TCGen.A = (c60 a b) := tc_inv a b (p151 a b)
theorem p153 : (c61 a b) * TCGen.eval a b TCGen.B = (c62 a b) := rfl
theorem p154 : (c62 a b) * TCGen.eval a b TCGen.b = (c61 a b) := tc_inv a b (p153 a b)
theorem p155 : (c62 a b) * TCGen.eval a b TCGen.a = (c63 a b) := rfl
theorem p156 : (c63 a b) * TCGen.eval a b TCGen.A = (c62 a b) := tc_inv a b (p155 a b)
theorem p157 : (c63 a b) * TCGen.eval a b TCGen.a = (c64 a b) := rfl
theorem p158 : (c64 a b) * TCGen.eval a b TCGen.A = (c63 a b) := tc_inv a b (p157 a b)
theorem p159 : (c64 a b) * TCGen.eval a b TCGen.a = (c65 a b) := rfl
theorem p160 : (c65 a b) * TCGen.eval a b TCGen.A = (c64 a b) := tc_inv a b (p159 a b)
theorem p161 : (c65 a b) * TCGen.eval a b TCGen.B = (c66 a b) := rfl
theorem p162 : (c66 a b) * TCGen.eval a b TCGen.b = (c65 a b) := tc_inv a b (p161 a b)
theorem p163 : (c66 a b) * TCGen.eval a b TCGen.a = (c30 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p2 a b)) (p4 a b)) (p123 a b)) (p147 a b)) (p149 a b)) (p151 a b)) (p153 a b)) (p155 a b)) (p157 a b)) (p159 a b)) (p161 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p8 a b)) (p39 a b)) (p71 a b)) rfl
theorem p164 : (c30 a b) * TCGen.eval a b TCGen.A = (c66 a b) := tc_inv a b (p163 a b)
theorem p165 : (c17 a b) * TCGen.eval a b TCGen.A = (c67 a b) := rfl
theorem p166 : (c67 a b) * TCGen.eval a b TCGen.a = (c17 a b) := tc_inv a b (p165 a b)
theorem p167 : (c18 a b) * TCGen.eval a b TCGen.b = (c68 a b) := rfl
theorem p168 : (c68 a b) * TCGen.eval a b TCGen.B = (c18 a b) := tc_inv a b (p167 a b)
theorem p169 : (c68 a b) * TCGen.eval a b TCGen.A = (c69 a b) := rfl
theorem p170 : (c69 a b) * TCGen.eval a b TCGen.a = (c68 a b) := tc_inv a b (p169 a b)
theorem p171 : (c68 a b) * TCGen.eval a b TCGen.a = (c70 a b) := rfl
theorem p172 : (c70 a b) * TCGen.eval a b TCGen.A = (c68 a b) := tc_inv a b (p171 a b)
theorem p173 : (c70 a b) * TCGen.eval a b TCGen.b = (c71 a b) := rfl
theorem p174 : (c71 a b) * TCGen.eval a b TCGen.B = (c70 a b) := tc_inv a b (p173 a b)
theorem p175 : (c71 a b) * TCGen.eval a b TCGen.A = (c72 a b) := rfl
theorem p176 : (c72 a b) * TCGen.eval a b TCGen.a = (c71 a b) := tc_inv a b (p175 a b)
theorem p177 : (c72 a b) * TCGen.eval a b TCGen.a = (c35 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p2 a b)) (p40 a b)) (p165 a b)) (p166 a b)) (p42 a b)) (p167 a b)) (p169 a b)) (p170 a b)) (p171 a b)) (p173 a b)) (p175 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p28 a b)) (p87 a b)) rfl
theorem p178 : (c71 a b) = (c35 a b) := tc_col a b rfl (p176 a b) (p177 a b)
theorem p179 : (c35 a b) = (c71 a b) := tc_sym (p178 a b)
theorem p180 : (c71 a b) = (c35 a b) := tc_sym (p179 a b)
theorem p181 : (c35 a b) = (c71 a b) := tc_sym (p180 a b)
theorem p182 : (c35 a b) * TCGen.eval a b TCGen.A = (c72 a b) := tc_cong a b (p181 a b) (p175 a b) rfl
theorem p183 : (c72 a b) * TCGen.eval a b TCGen.a = (c35 a b) := tc_inv a b (p182 a b)
theorem p184 : (c35 a b) = (c71 a b) := tc_sym (p180 a b)
theorem p185 : (c35 a b) * TCGen.eval a b TCGen.B = (c70 a b) := tc_cong a b (p184 a b) (p174 a b) rfl
theorem p186 : (c70 a b) * TCGen.eval a b TCGen.b = (c35 a b) := tc_inv a b (p185 a b)
theorem p187 : (c17 a b) * TCGen.eval a b TCGen.b = (c73 a b) := rfl
theorem p188 : (c73 a b) * TCGen.eval a b TCGen.B = (c17 a b) := tc_inv a b (p187 a b)
theorem p189 : (c73 a b) * TCGen.eval a b TCGen.a = (c74 a b) := rfl
theorem p190 : (c74 a b) * TCGen.eval a b TCGen.A = (c73 a b) := tc_inv a b (p189 a b)
theorem p191 : (c74 a b) * TCGen.eval a b TCGen.a = (c75 a b) := rfl
theorem p192 : (c75 a b) * TCGen.eval a b TCGen.A = (c74 a b) := tc_inv a b (p191 a b)
theorem p193 : (c75 a b) * TCGen.eval a b TCGen.b = (c76 a b) := rfl
theorem p194 : (c76 a b) * TCGen.eval a b TCGen.B = (c75 a b) := tc_inv a b (p193 a b)
theorem p195 : (c76 a b) * TCGen.eval a b TCGen.b = (c77 a b) := rfl
theorem p196 : (c77 a b) * TCGen.eval a b TCGen.B = (c76 a b) := tc_inv a b (p195 a b)
theorem p197 : (c77 a b) * TCGen.eval a b TCGen.a = (c78 a b) := rfl
theorem p198 : (c78 a b) * TCGen.eval a b TCGen.A = (c77 a b) := tc_inv a b (p197 a b)
theorem p199 : (c78 a b) * TCGen.eval a b TCGen.a = (c79 a b) := rfl
theorem p200 : (c79 a b) * TCGen.eval a b TCGen.A = (c78 a b) := tc_inv a b (p199 a b)
theorem p201 : (c79 a b) * TCGen.eval a b TCGen.b = (c80 a b) := rfl
theorem p202 : (c80 a b) * TCGen.eval a b TCGen.B = (c79 a b) := tc_inv a b (p201 a b)
theorem p203 : (c80 a b) * TCGen.eval a b TCGen.b = (c81 a b) := rfl
theorem p204 : (c81 a b) * TCGen.eval a b TCGen.B = (c80 a b) := tc_inv a b (p203 a b)
theorem p205 : (c81 a b) * TCGen.eval a b TCGen.a = (c41 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p2 a b)) (p40 a b)) (p187 a b)) (p189 a b)) (p191 a b)) (p193 a b)) (p195 a b)) (p197 a b)) (p199 a b)) (p201 a b)) (p203 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p15 a b)) (p13 a b)) (p105 a b)) rfl
theorem p206 : (c41 a b) * TCGen.eval a b TCGen.A = (c81 a b) := tc_inv a b (p205 a b)
theorem p207 : (c24 a b) * TCGen.eval a b TCGen.A = (c82 a b) := rfl
theorem p208 : (c82 a b) * TCGen.eval a b TCGen.a = (c24 a b) := tc_inv a b (p207 a b)
theorem p209 : (c25 a b) * TCGen.eval a b TCGen.B = (c83 a b) := rfl
theorem p210 : (c83 a b) * TCGen.eval a b TCGen.b = (c25 a b) := tc_inv a b (p209 a b)
theorem p211 : (c83 a b) * TCGen.eval a b TCGen.A = (c84 a b) := rfl
theorem p212 : (c84 a b) * TCGen.eval a b TCGen.a = (c83 a b) := tc_inv a b (p211 a b)
theorem p213 : (c83 a b) * TCGen.eval a b TCGen.a = (c85 a b) := rfl
theorem p214 : (c85 a b) * TCGen.eval a b TCGen.A = (c83 a b) := tc_inv a b (p213 a b)
theorem p215 : (c85 a b) * TCGen.eval a b TCGen.B = (c86 a b) := rfl
theorem p216 : (c86 a b) * TCGen.eval a b TCGen.b = (c85 a b) := tc_inv a b (p215 a b)
theorem p217 : (c86 a b) * TCGen.eval a b TCGen.A = (c87 a b) := rfl
theorem p218 : (c87 a b) * TCGen.eval a b TCGen.a = (c86 a b) := tc_inv a b (p217 a b)
theorem p219 : (c87 a b) * TCGen.eval a b TCGen.a = (c31 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p2 a b)) (p56 a b)) (p207 a b)) (p208 a b)) (p58 a b)) (p209 a b)) (p211 a b)) (p212 a b)) (p213 a b)) (p215 a b)) (p217 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p16 a b)) (p72 a b)) rfl
theorem p220 : (c86 a b) = (c31 a b) := tc_col a b rfl (p218 a b) (p219 a b)
theorem p221 : (c31 a b) = (c86 a b) := tc_sym (p220 a b)
theorem p222 : (c86 a b) = (c31 a b) := tc_sym (p221 a b)
theorem p223 : (c31 a b) = (c86 a b) := tc_sym (p222 a b)
theorem p224 : (c31 a b) * TCGen.eval a b TCGen.A = (c87 a b) := tc_cong a b (p223 a b) (p217 a b) rfl
theorem p225 : (c87 a b) * TCGen.eval a b TCGen.a = (c31 a b) := tc_inv a b (p224 a b)
theorem p226 : (c31 a b) = (c86 a b) := tc_sym (p222 a b)
theorem p227 : (c31 a b) * TCGen.eval a b TCGen.b = (c85 a b) := tc_cong a b (p226 a b) (p216 a b) rfl
theorem p228 : (c85 a b) * TCGen.eval a b TCGen.B = (c31 a b) := tc_inv a b (p227 a b)
theorem p229 : (c24 a b) * TCGen.eval a b TCGen.B = (c88 a b) := rfl
theorem p230 : (c88 a b) * TCGen.eval a b TCGen.b = (c24 a b) := tc_inv a b (p229 a b)
theorem p231 : (c88 a b) * TCGen.eval a b TCGen.a = (c89 a b) := rfl
theorem p233 : (c89 a b) * TCGen.eval a b TCGen.a = (c90 a b) := rfl
theorem p235 : (c90 a b) * TCGen.eval a b TCGen.B = (c91 a b) := rfl
theorem p237 : (c91 a b) * TCGen.eval a b TCGen.B = (c92 a b) := rfl
theorem p238 : (c92 a b) * TCGen.eval a b TCGen.b = (c91 a b) := tc_inv a b (p237 a b)
theorem p239 : (c92 a b) * TCGen.eval a b TCGen.a = (c93 a b) := rfl
theorem p240 : (c93 a b) * TCGen.eval a b TCGen.A = (c92 a b) := tc_inv a b (p239 a b)
theorem p241 : (c93 a b) * TCGen.eval a b TCGen.a = (c94 a b) := rfl
theorem p242 : (c94 a b) * TCGen.eval a b TCGen.A = (c93 a b) := tc_inv a b (p241 a b)
theorem p243 : (c94 a b) * TCGen.eval a b TCGen.B = (c95 a b) := rfl
theorem p244 : (c95 a b) * TCGen.eval a b TCGen.b = (c94 a b) := tc_inv a b (p243 a b)
theorem p245 : (c95 a b) * TCGen.eval a b TCGen.B = (c81 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p2 a b)) (p56 a b)) (p229 a b)) (p231 a b)) (p233 a b)) (p235 a b)) (p237 a b)) (p239 a b)) (p241 a b)) (p243 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p8 a b)) (p10 a b)) (p105 a b)) (p206 a b)) rfl
theorem p246 : (c81 a b) * TCGen.eval a b TCGen.b = (c95 a b) := tc_inv a b (p245 a b)
theorem p247 : (c8 a b) * TCGen.eval a b TCGen.B = (c96 a b) := rfl
theorem p248 : (c96 a b) * TCGen.eval a b TCGen.b = (c8 a b) := tc_inv a b (p247 a b)
theorem p249 : (c96 a b) * TCGen.eval a b TCGen.a = (c97 a b) := rfl
theorem p250 : (c97 a b) * TCGen.eval a b TCGen.A = (c96 a b) := tc_inv a b (p249 a b)
theorem p251 : (c97 a b) * TCGen.eval a b TCGen.b = (c98 a b) := rfl
theorem p252 : (c98 a b) * TCGen.eval a b TCGen.B = (c97 a b) := tc_inv a b (p251 a b)
theorem p253 : (c98 a b) * TCGen.eval a b TCGen.a = (c99 a b) := rfl
theorem p254 : (c99 a b) * TCGen.eval a b TCGen.A = (c98 a b) := tc_inv a b (p253 a b)
theorem p255 : (c99 a b) * TCGen.eval a b TCGen.B = (c100 a b) := rfl
theorem p256 : (c100 a b) * TCGen.eval a b TCGen.b = (c99 a b) := tc_inv a b (p255 a b)
theorem p257 : (c100 a b) * TCGen.eval a b TCGen.a = (c101 a b) := rfl
theorem p258 : (c101 a b) * TCGen.eval a b TCGen.A = (c100 a b) := tc_inv a b (p257 a b)
theorem p259 : (c101 a b) * TCGen.eval a b TCGen.b = (c102 a b) := rfl
theorem p260 : (c102 a b) * TCGen.eval a b TCGen.B = (c101 a b) := tc_inv a b (p259 a b)
theorem p261 : (c102 a b) * TCGen.eval a b TCGen.a = (c103 a b) := rfl
theorem p262 : (c103 a b) * TCGen.eval a b TCGen.A = (c102 a b) := tc_inv a b (p261 a b)
theorem p263 : (c103 a b) * TCGen.eval a b TCGen.B = (c104 a b) := rfl
theorem p264 : (c104 a b) * TCGen.eval a b TCGen.b = (c103 a b) := tc_inv a b (p263 a b)
theorem p265 : (c104 a b) * TCGen.eval a b TCGen.a = (c105 a b) := rfl
theorem p266 : (c105 a b) * TCGen.eval a b TCGen.A = (c104 a b) := tc_inv a b (p265 a b)
theorem p267 : (c105 a b) * TCGen.eval a b TCGen.b = (c16 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p16 a b)) (p18 a b)) (p247 a b)) (p249 a b)) (p251 a b)) (p253 a b)) (p255 a b)) (p257 a b)) (p259 a b)) (p261 a b)) (p263 a b)) (p265 a b)) (path_step a b (path_step a b (path_nil a b (c0 a b)) (p8 a b)) (p39 a b)) rfl
theorem p268 : (c16 a b) * TCGen.eval a b TCGen.B = (c105 a b) := tc_inv a b (p267 a b)
theorem p269 : (c85 a b) * TCGen.eval a b TCGen.a = (c106 a b) := rfl
theorem p270 : (c106 a b) * TCGen.eval a b TCGen.A = (c85 a b) := tc_inv a b (p269 a b)
theorem p271 : (c106 a b) * TCGen.eval a b TCGen.b = (c107 a b) := rfl
theorem p272 : (c107 a b) * TCGen.eval a b TCGen.B = (c106 a b) := tc_inv a b (p271 a b)
theorem p273 : (c107 a b) * TCGen.eval a b TCGen.A = (c108 a b) := rfl
theorem p274 : (c108 a b) * TCGen.eval a b TCGen.a = (c107 a b) := tc_inv a b (p273 a b)
theorem p275 : (c108 a b) * TCGen.eval a b TCGen.b = (c109 a b) := rfl
theorem p276 : (c109 a b) * TCGen.eval a b TCGen.B = (c108 a b) := tc_inv a b (p275 a b)
theorem p277 : (c109 a b) * TCGen.eval a b TCGen.a = (c110 a b) := rfl
theorem p278 : (c110 a b) * TCGen.eval a b TCGen.A = (c109 a b) := tc_inv a b (p277 a b)
theorem p279 : (c110 a b) * TCGen.eval a b TCGen.b = (c111 a b) := rfl
theorem p280 : (c111 a b) * TCGen.eval a b TCGen.B = (c110 a b) := tc_inv a b (p279 a b)
theorem p281 : (c111 a b) * TCGen.eval a b TCGen.A = (c112 a b) := rfl
theorem p282 : (c112 a b) * TCGen.eval a b TCGen.a = (c111 a b) := tc_inv a b (p281 a b)
theorem p283 : (c112 a b) * TCGen.eval a b TCGen.b = (c113 a b) := rfl
theorem p284 : (c113 a b) * TCGen.eval a b TCGen.B = (c112 a b) := tc_inv a b (p283 a b)
theorem p285 : (c113 a b) * TCGen.eval a b TCGen.a = (c114 a b) := rfl
theorem p286 : (c114 a b) * TCGen.eval a b TCGen.A = (c113 a b) := tc_inv a b (p285 a b)
theorem p287 : (c114 a b) * TCGen.eval a b TCGen.b = (c48 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p16 a b)) (p72 a b)) (p227 a b)) (p269 a b)) (p271 a b)) (p273 a b)) (p275 a b)) (p277 a b)) (p279 a b)) (p281 a b)) (p283 a b)) (p285 a b)) (path_step a b (path_step a b (path_nil a b (c0 a b)) (p15 a b)) (p120 a b)) rfl
theorem p288 : (c48 a b) * TCGen.eval a b TCGen.B = (c114 a b) := tc_inv a b (p287 a b)
theorem p289 : (c31 a b) * TCGen.eval a b TCGen.B = (c115 a b) := rfl
theorem p290 : (c115 a b) * TCGen.eval a b TCGen.b = (c31 a b) := tc_inv a b (p289 a b)
theorem p291 : (c115 a b) * TCGen.eval a b TCGen.a = (c116 a b) := rfl
theorem p292 : (c116 a b) * TCGen.eval a b TCGen.A = (c115 a b) := tc_inv a b (p291 a b)
theorem p293 : (c116 a b) * TCGen.eval a b TCGen.b = (c117 a b) := rfl
theorem p294 : (c117 a b) * TCGen.eval a b TCGen.B = (c116 a b) := tc_inv a b (p293 a b)
theorem p295 : (c117 a b) * TCGen.eval a b TCGen.A = (c118 a b) := rfl
theorem p296 : (c118 a b) * TCGen.eval a b TCGen.a = (c117 a b) := tc_inv a b (p295 a b)
theorem p297 : (c118 a b) * TCGen.eval a b TCGen.B = (c119 a b) := rfl
theorem p298 : (c119 a b) * TCGen.eval a b TCGen.b = (c118 a b) := tc_inv a b (p297 a b)
theorem p299 : (c119 a b) * TCGen.eval a b TCGen.a = (c120 a b) := rfl
theorem p300 : (c120 a b) * TCGen.eval a b TCGen.A = (c119 a b) := tc_inv a b (p299 a b)
theorem p301 : (c120 a b) * TCGen.eval a b TCGen.b = (c121 a b) := rfl
theorem p302 : (c121 a b) * TCGen.eval a b TCGen.B = (c120 a b) := tc_inv a b (p301 a b)
theorem p303 : (c121 a b) * TCGen.eval a b TCGen.A = (c122 a b) := rfl
theorem p304 : (c122 a b) * TCGen.eval a b TCGen.a = (c121 a b) := tc_inv a b (p303 a b)
theorem p305 : (c122 a b) * TCGen.eval a b TCGen.B = (c123 a b) := rfl
theorem p306 : (c123 a b) * TCGen.eval a b TCGen.b = (c122 a b) := tc_inv a b (p305 a b)
theorem p307 : (c123 a b) * TCGen.eval a b TCGen.a = (c124 a b) := rfl
theorem p308 : (c124 a b) * TCGen.eval a b TCGen.A = (c123 a b) := tc_inv a b (p307 a b)
theorem p309 : (c124 a b) * TCGen.eval a b TCGen.b = (c46 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p16 a b)) (p72 a b)) (p289 a b)) (p291 a b)) (p293 a b)) (p295 a b)) (p297 a b)) (p299 a b)) (p301 a b)) (p303 a b)) (p305 a b)) (p307 a b)) (path_step a b (path_step a b (path_nil a b (c0 a b)) (p8 a b)) (p116 a b)) rfl
theorem p310 : (c46 a b) * TCGen.eval a b TCGen.B = (c124 a b) := tc_inv a b (p309 a b)
theorem p311 : (c13 a b) * TCGen.eval a b TCGen.b = (c125 a b) := rfl
theorem p312 : (c125 a b) * TCGen.eval a b TCGen.B = (c13 a b) := tc_inv a b (p311 a b)
theorem p313 : (c125 a b) * TCGen.eval a b TCGen.b = (c126 a b) := rfl
theorem p314 : (c126 a b) * TCGen.eval a b TCGen.B = (c125 a b) := tc_inv a b (p313 a b)
theorem p315 : (c126 a b) * TCGen.eval a b TCGen.b = (c127 a b) := rfl
theorem p316 : (c127 a b) * TCGen.eval a b TCGen.B = (c126 a b) := tc_inv a b (p315 a b)
theorem p317 : (c127 a b) * TCGen.eval a b TCGen.a = (c128 a b) := rfl
theorem p319 : (c128 a b) * TCGen.eval a b TCGen.b = (c129 a b) := rfl
theorem p321 : (c129 a b) * TCGen.eval a b TCGen.b = (c105 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p16 a b)) (p74 a b)) (p91 a b)) (p30 a b)) (p311 a b)) (p313 a b)) (p315 a b)) (p317 a b)) (p319 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p15 a b)) (p13 a b)) (p11 a b)) (p39 a b)) (p268 a b)) rfl
theorem p322 : (c105 a b) * TCGen.eval a b TCGen.B = (c129 a b) := tc_inv a b (p321 a b)
theorem p323 : (c96 a b) * TCGen.eval a b TCGen.B = (c130 a b) := rfl
theorem p324 : (c130 a b) * TCGen.eval a b TCGen.b = (c96 a b) := tc_inv a b (p323 a b)
theorem p325 : (c130 a b) * TCGen.eval a b TCGen.B = (c131 a b) := rfl
theorem p326 : (c131 a b) * TCGen.eval a b TCGen.b = (c130 a b) := tc_inv a b (p325 a b)
theorem p327 : (c131 a b) * TCGen.eval a b TCGen.a = (c132 a b) := rfl
theorem p329 : (c132 a b) * TCGen.eval a b TCGen.B = (c133 a b) := rfl
theorem p331 : (c133 a b) * TCGen.eval a b TCGen.B = (c134 a b) := rfl
theorem p332 : (c134 a b) * TCGen.eval a b TCGen.b = (c133 a b) := tc_inv a b (p331 a b)
theorem p333 : (c134 a b) * TCGen.eval a b TCGen.B = (c11 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p0 a b)) (p28 a b)) (p90 a b)) (p75 a b)) (p18 a b)) (p247 a b)) (p323 a b)) (p325 a b)) (p327 a b)) (p329 a b)) (p331 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c0 a b)) (p8 a b)) (p10 a b)) (p12 a b)) (p27 a b)) rfl
theorem p334 : (c11 a b) * TCGen.eval a b TCGen.b = (c134 a b) := tc_inv a b (p333 a b)
theorem p335 : (c13 a b) * TCGen.eval a b TCGen.a = (c135 a b) := rfl
theorem p336 : (c135 a b) * TCGen.eval a b TCGen.A = (c13 a b) := tc_inv a b (p335 a b)
theorem p337 : (c15 a b) * TCGen.eval a b TCGen.a = (c136 a b) := rfl
theorem p338 : (c136 a b) * TCGen.eval a b TCGen.A = (c15 a b) := tc_inv a b (p337 a b)
theorem p340 : (c8 a b) * TCGen.eval a b TCGen.a = (c137 a b) := rfl
theorem p341 : (c137 a b) * TCGen.eval a b TCGen.A = (c8 a b) := tc_inv a b (p340 a b)
theorem p342 : (c10 a b) * TCGen.eval a b TCGen.a = (c138 a b) := rfl
theorem p343 : (c138 a b) * TCGen.eval a b TCGen.A = (c10 a b) := tc_inv a b (p342 a b)
theorem p345 : (c14 a b) * TCGen.eval a b TCGen.B = (c139 a b) := rfl
theorem p346 : (c139 a b) * TCGen.eval a b TCGen.b = (c14 a b) := tc_inv a b (p345 a b)
theorem p348 : (c10 a b) * TCGen.eval a b TCGen.B = (c140 a b) := rfl
theorem p349 : (c140 a b) * TCGen.eval a b TCGen.b = (c10 a b) := tc_inv a b (p348 a b)
theorem p351 : (c9 a b) * TCGen.eval a b TCGen.b = (c141 a b) := rfl
theorem p352 : (c141 a b) * TCGen.eval a b TCGen.B = (c9 a b) := tc_inv a b (p351 a b)
theorem p354 : (c15 a b) * TCGen.eval a b TCGen.b = (c142 a b) := rfl
theorem p355 : (c142 a b) * TCGen.eval a b TCGen.B = (c15 a b) := tc_inv a b (p354 a b)
theorem p357 : (c52 a b) * TCGen.eval a b TCGen.b = (c143 a b) := rfl
theorem p358 : (c143 a b) * TCGen.eval a b TCGen.B = (c52 a b) := tc_inv a b (p357 a b)
theorem p359 : (c143 a b) * TCGen.eval a b TCGen.a = (c144 a b) := rfl
theorem p360 : (c144 a b) * TCGen.eval a b TCGen.A = (c143 a b) := tc_inv a b (p359 a b)
theorem p361 : (c144 a b) * TCGen.eval a b TCGen.a = (c145 a b) := rfl
theorem p362 : (c145 a b) * TCGen.eval a b TCGen.A = (c144 a b) := tc_inv a b (p361 a b)
theorem p363 : (c145 a b) * TCGen.eval a b TCGen.b = (c72 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p4 a b)) (p126 a b)) (p129 a b)) (p131 a b)) (p357 a b)) (p359 a b)) (p361 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p28 a b)) (p87 a b)) (p182 a b)) rfl
theorem p364 : (c72 a b) * TCGen.eval a b TCGen.B = (c145 a b) := tc_inv a b (p363 a b)
theorem p365 : (c60 a b) * TCGen.eval a b TCGen.B = (c146 a b) := rfl
theorem p366 : (c146 a b) * TCGen.eval a b TCGen.b = (c60 a b) := tc_inv a b (p365 a b)
theorem p367 : (c146 a b) * TCGen.eval a b TCGen.a = (c147 a b) := rfl
theorem p368 : (c147 a b) * TCGen.eval a b TCGen.A = (c146 a b) := tc_inv a b (p367 a b)
theorem p369 : (c147 a b) * TCGen.eval a b TCGen.a = (c148 a b) := rfl
theorem p370 : (c148 a b) * TCGen.eval a b TCGen.A = (c147 a b) := tc_inv a b (p369 a b)
theorem p371 : (c148 a b) * TCGen.eval a b TCGen.B = (c87 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p4 a b)) (p123 a b)) (p147 a b)) (p149 a b)) (p365 a b)) (p367 a b)) (p369 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p16 a b)) (p72 a b)) (p224 a b)) rfl
theorem p372 : (c87 a b) * TCGen.eval a b TCGen.b = (c148 a b) := tc_inv a b (p371 a b)
theorem p373 : (c73 a b) * TCGen.eval a b TCGen.A = (c149 a b) := rfl
theorem p374 : (c149 a b) * TCGen.eval a b TCGen.a = (c73 a b) := tc_inv a b (p373 a b)
theorem p375 : (c149 a b) * TCGen.eval a b TCGen.a = (c88 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p40 a b)) (p165 a b)) (p166 a b)) (p187 a b)) (p373 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p56 a b)) (p207 a b)) (p208 a b)) (p229 a b)) rfl
theorem p376 : (c73 a b) = (c88 a b) := tc_col a b rfl (p374 a b) (p375 a b)
theorem p377 : (c88 a b) = (c73 a b) := tc_sym (p376 a b)
theorem p378 : (c73 a b) = (c88 a b) := tc_sym (p377 a b)
theorem p379 : (c74 a b) = (c89 a b) := tc_col a b (p378 a b) (p189 a b) (p231 a b)
theorem p380 : (c89 a b) = (c74 a b) := tc_sym (p379 a b)
theorem p381 : (c73 a b) = (c88 a b) := tc_sym (p377 a b)
theorem p382 : (c73 a b) * TCGen.eval a b TCGen.b = (c24 a b) := tc_cong a b (p381 a b) (p230 a b) rfl
theorem p383 : (c24 a b) * TCGen.eval a b TCGen.B = (c73 a b) := tc_inv a b (p382 a b)
theorem p384 : (c74 a b) = (c89 a b) := tc_sym (p380 a b)
theorem p385 : (c75 a b) = (c90 a b) := tc_col a b (p384 a b) (p191 a b) (p233 a b)
theorem p386 : (c90 a b) = (c75 a b) := tc_sym (p385 a b)
theorem p387 : (c75 a b) = (c90 a b) := tc_sym (p386 a b)
theorem p388 : (c75 a b) * TCGen.eval a b TCGen.B = (c91 a b) := tc_cong a b (p387 a b) (p235 a b) rfl
theorem p389 : (c91 a b) * TCGen.eval a b TCGen.b = (c75 a b) := tc_inv a b (p388 a b)
theorem p390 : (c74 a b) * TCGen.eval a b TCGen.b = (c150 a b) := rfl
theorem p391 : (c150 a b) * TCGen.eval a b TCGen.B = (c74 a b) := tc_inv a b (p390 a b)
theorem p392 : (c150 a b) * TCGen.eval a b TCGen.b = (c151 a b) := rfl
theorem p393 : (c151 a b) * TCGen.eval a b TCGen.B = (c150 a b) := tc_inv a b (p392 a b)
theorem p394 : (c151 a b) * TCGen.eval a b TCGen.a = (c152 a b) := rfl
theorem p395 : (c152 a b) * TCGen.eval a b TCGen.A = (c151 a b) := tc_inv a b (p394 a b)
theorem p396 : (c152 a b) * TCGen.eval a b TCGen.b = (c153 a b) := rfl
theorem p397 : (c153 a b) * TCGen.eval a b TCGen.B = (c152 a b) := tc_inv a b (p396 a b)
theorem p398 : (c153 a b) * TCGen.eval a b TCGen.b = (c33 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p40 a b)) (p187 a b)) (p189 a b)) (p390 a b)) (p392 a b)) (p394 a b)) (p396 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p28 a b)) (p90 a b)) (p76 a b)) rfl
theorem p399 : (c33 a b) * TCGen.eval a b TCGen.B = (c153 a b) := tc_inv a b (p398 a b)
theorem p400 : (c74 a b) * TCGen.eval a b TCGen.B = (c154 a b) := rfl
theorem p401 : (c154 a b) * TCGen.eval a b TCGen.b = (c74 a b) := tc_inv a b (p400 a b)
theorem p402 : (c154 a b) * TCGen.eval a b TCGen.B = (c155 a b) := rfl
theorem p403 : (c155 a b) * TCGen.eval a b TCGen.b = (c154 a b) := tc_inv a b (p402 a b)
theorem p404 : (c155 a b) * TCGen.eval a b TCGen.a = (c156 a b) := rfl
theorem p405 : (c156 a b) * TCGen.eval a b TCGen.A = (c155 a b) := tc_inv a b (p404 a b)
theorem p406 : (c156 a b) * TCGen.eval a b TCGen.B = (c157 a b) := rfl
theorem p407 : (c157 a b) * TCGen.eval a b TCGen.b = (c156 a b) := tc_inv a b (p406 a b)
theorem p408 : (c157 a b) * TCGen.eval a b TCGen.B = (c33 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p56 a b)) (p383 a b)) (p189 a b)) (p400 a b)) (p402 a b)) (p404 a b)) (p406 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p16 a b)) (p74 a b)) (p76 a b)) rfl
theorem p409 : (c33 a b) * TCGen.eval a b TCGen.b = (c157 a b) := tc_inv a b (p408 a b)
theorem p410 : (c46 a b) * TCGen.eval a b TCGen.a = (c158 a b) := rfl
theorem p411 : (c158 a b) * TCGen.eval a b TCGen.A = (c46 a b) := tc_inv a b (p410 a b)
theorem p412 : (c158 a b) * TCGen.eval a b TCGen.a = (c159 a b) := rfl
theorem p413 : (c159 a b) * TCGen.eval a b TCGen.A = (c158 a b) := tc_inv a b (p412 a b)
theorem p414 : (c159 a b) * TCGen.eval a b TCGen.b = (c160 a b) := rfl
theorem p416 : (c160 a b) * TCGen.eval a b TCGen.a = (c161 a b) := rfl
theorem p418 : (c161 a b) * TCGen.eval a b TCGen.a = (c162 a b) := rfl
theorem p420 : (c162 a b) * TCGen.eval a b TCGen.a = (c163 a b) := rfl
theorem p421 : (c163 a b) * TCGen.eval a b TCGen.A = (c162 a b) := tc_inv a b (p420 a b)
theorem p422 : (c163 a b) * TCGen.eval a b TCGen.b = (c164 a b) := rfl
theorem p423 : (c164 a b) * TCGen.eval a b TCGen.B = (c163 a b) := tc_inv a b (p422 a b)
theorem p424 : (c164 a b) * TCGen.eval a b TCGen.a = (c72 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p4 a b)) (p6 a b)) (p8 a b)) (p116 a b)) (p410 a b)) (p412 a b)) (p414 a b)) (p416 a b)) (p418 a b)) (p420 a b)) (p422 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p28 a b)) (p87 a b)) (p182 a b)) rfl
theorem p425 : (c72 a b) * TCGen.eval a b TCGen.A = (c164 a b) := tc_inv a b (p424 a b)
theorem p426 : (c48 a b) * TCGen.eval a b TCGen.a = (c165 a b) := rfl
theorem p427 : (c165 a b) * TCGen.eval a b TCGen.A = (c48 a b) := tc_inv a b (p426 a b)
theorem p428 : (c165 a b) * TCGen.eval a b TCGen.a = (c166 a b) := rfl
theorem p429 : (c166 a b) * TCGen.eval a b TCGen.A = (c165 a b) := tc_inv a b (p428 a b)
theorem p430 : (c166 a b) * TCGen.eval a b TCGen.B = (c167 a b) := rfl
theorem p432 : (c167 a b) * TCGen.eval a b TCGen.a = (c168 a b) := rfl
theorem p434 : (c168 a b) * TCGen.eval a b TCGen.a = (c169 a b) := rfl
theorem p436 : (c169 a b) * TCGen.eval a b TCGen.a = (c170 a b) := rfl
theorem p437 : (c170 a b) * TCGen.eval a b TCGen.A = (c169 a b) := tc_inv a b (p436 a b)
theorem p438 : (c170 a b) * TCGen.eval a b TCGen.B = (c171 a b) := rfl
theorem p439 : (c171 a b) * TCGen.eval a b TCGen.b = (c170 a b) := tc_inv a b (p438 a b)
theorem p440 : (c171 a b) * TCGen.eval a b TCGen.a = (c87 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p4 a b)) (p6 a b)) (p15 a b)) (p120 a b)) (p426 a b)) (p428 a b)) (p430 a b)) (p432 a b)) (p434 a b)) (p436 a b)) (p438 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p16 a b)) (p72 a b)) (p224 a b)) rfl
theorem p441 : (c87 a b) * TCGen.eval a b TCGen.A = (c171 a b) := tc_inv a b (p440 a b)
theorem p442 : (c50 a b) * TCGen.eval a b TCGen.A = (c172 a b) := rfl
theorem p443 : (c172 a b) * TCGen.eval a b TCGen.a = (c50 a b) := tc_inv a b (p442 a b)
theorem p444 : (c51 a b) * TCGen.eval a b TCGen.b = (c173 a b) := rfl
theorem p445 : (c173 a b) * TCGen.eval a b TCGen.B = (c51 a b) := tc_inv a b (p444 a b)
theorem p446 : (c173 a b) * TCGen.eval a b TCGen.A = (c174 a b) := rfl
theorem p447 : (c174 a b) * TCGen.eval a b TCGen.a = (c173 a b) := tc_inv a b (p446 a b)
theorem p448 : (c173 a b) * TCGen.eval a b TCGen.a = (c175 a b) := rfl
theorem p449 : (c175 a b) * TCGen.eval a b TCGen.A = (c173 a b) := tc_inv a b (p448 a b)
theorem p450 : (c175 a b) * TCGen.eval a b TCGen.b = (c176 a b) := rfl
theorem p451 : (c176 a b) * TCGen.eval a b TCGen.B = (c175 a b) := tc_inv a b (p450 a b)
theorem p452 : (c176 a b) * TCGen.eval a b TCGen.A = (c177 a b) := rfl
theorem p453 : (c177 a b) * TCGen.eval a b TCGen.a = (c176 a b) := tc_inv a b (p452 a b)
theorem p454 : (c177 a b) * TCGen.eval a b TCGen.a = (c82 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p4 a b)) (p126 a b)) (p442 a b)) (p443 a b)) (p129 a b)) (p444 a b)) (p446 a b)) (p447 a b)) (p448 a b)) (p450 a b)) (p452 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p56 a b)) (p207 a b)) rfl
theorem p455 : (c176 a b) = (c82 a b) := tc_col a b rfl (p453 a b) (p454 a b)
theorem p456 : (c82 a b) = (c176 a b) := tc_sym (p455 a b)
theorem p457 : (c176 a b) = (c82 a b) := tc_sym (p456 a b)
theorem p458 : (c82 a b) = (c176 a b) := tc_sym (p457 a b)
theorem p459 : (c82 a b) * TCGen.eval a b TCGen.A = (c177 a b) := tc_cong a b (p458 a b) (p452 a b) rfl
theorem p460 : (c177 a b) * TCGen.eval a b TCGen.a = (c82 a b) := tc_inv a b (p459 a b)
theorem p461 : (c82 a b) = (c176 a b) := tc_sym (p457 a b)
theorem p462 : (c82 a b) * TCGen.eval a b TCGen.B = (c175 a b) := tc_cong a b (p461 a b) (p451 a b) rfl
theorem p463 : (c175 a b) * TCGen.eval a b TCGen.b = (c82 a b) := tc_inv a b (p462 a b)
theorem p464 : (c50 a b) * TCGen.eval a b TCGen.b = (c178 a b) := rfl
theorem p465 : (c178 a b) * TCGen.eval a b TCGen.B = (c50 a b) := tc_inv a b (p464 a b)
theorem p466 : (c178 a b) * TCGen.eval a b TCGen.a = (c179 a b) := rfl
theorem p467 : (c179 a b) * TCGen.eval a b TCGen.A = (c178 a b) := tc_inv a b (p466 a b)
theorem p468 : (c179 a b) * TCGen.eval a b TCGen.a = (c180 a b) := rfl
theorem p469 : (c180 a b) * TCGen.eval a b TCGen.A = (c179 a b) := tc_inv a b (p468 a b)
theorem p470 : (c180 a b) * TCGen.eval a b TCGen.b = (c181 a b) := rfl
theorem p471 : (c181 a b) * TCGen.eval a b TCGen.B = (c180 a b) := tc_inv a b (p470 a b)
theorem p472 : (c181 a b) * TCGen.eval a b TCGen.b = (c182 a b) := rfl
theorem p473 : (c182 a b) * TCGen.eval a b TCGen.B = (c181 a b) := tc_inv a b (p472 a b)
theorem p474 : (c182 a b) * TCGen.eval a b TCGen.a = (c183 a b) := rfl
theorem p475 : (c183 a b) * TCGen.eval a b TCGen.A = (c182 a b) := tc_inv a b (p474 a b)
theorem p476 : (c183 a b) * TCGen.eval a b TCGen.a = (c184 a b) := rfl
theorem p477 : (c184 a b) * TCGen.eval a b TCGen.A = (c183 a b) := tc_inv a b (p476 a b)
theorem p478 : (c184 a b) * TCGen.eval a b TCGen.b = (c185 a b) := rfl
theorem p479 : (c185 a b) * TCGen.eval a b TCGen.B = (c184 a b) := tc_inv a b (p478 a b)
theorem p480 : (c185 a b) * TCGen.eval a b TCGen.b = (c186 a b) := rfl
theorem p481 : (c186 a b) * TCGen.eval a b TCGen.B = (c185 a b) := tc_inv a b (p480 a b)
theorem p482 : (c186 a b) * TCGen.eval a b TCGen.a = (c33 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p4 a b)) (p126 a b)) (p464 a b)) (p466 a b)) (p468 a b)) (p470 a b)) (p472 a b)) (p474 a b)) (p476 a b)) (p478 a b)) (p480 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p28 a b)) (p90 a b)) (p76 a b)) rfl
theorem p483 : (c33 a b) * TCGen.eval a b TCGen.A = (c186 a b) := tc_inv a b (p482 a b)
theorem p484 : (c49 a b) * TCGen.eval a b TCGen.A = (c187 a b) := rfl
theorem p485 : (c187 a b) * TCGen.eval a b TCGen.a = (c49 a b) := tc_inv a b (p484 a b)
theorem p486 : (c59 a b) * TCGen.eval a b TCGen.B = (c188 a b) := rfl
theorem p487 : (c188 a b) * TCGen.eval a b TCGen.b = (c59 a b) := tc_inv a b (p486 a b)
theorem p488 : (c188 a b) * TCGen.eval a b TCGen.A = (c189 a b) := rfl
theorem p489 : (c189 a b) * TCGen.eval a b TCGen.a = (c188 a b) := tc_inv a b (p488 a b)
theorem p490 : (c188 a b) * TCGen.eval a b TCGen.a = (c190 a b) := rfl
theorem p491 : (c190 a b) * TCGen.eval a b TCGen.A = (c188 a b) := tc_inv a b (p490 a b)
theorem p492 : (c190 a b) * TCGen.eval a b TCGen.B = (c191 a b) := rfl
theorem p493 : (c191 a b) * TCGen.eval a b TCGen.b = (c190 a b) := tc_inv a b (p492 a b)
theorem p494 : (c191 a b) * TCGen.eval a b TCGen.A = (c192 a b) := rfl
theorem p495 : (c192 a b) * TCGen.eval a b TCGen.a = (c191 a b) := tc_inv a b (p494 a b)
theorem p496 : (c192 a b) * TCGen.eval a b TCGen.a = (c67 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p4 a b)) (p123 a b)) (p484 a b)) (p485 a b)) (p147 a b)) (p486 a b)) (p488 a b)) (p489 a b)) (p490 a b)) (p492 a b)) (p494 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p40 a b)) (p165 a b)) rfl
theorem p497 : (c191 a b) = (c67 a b) := tc_col a b rfl (p495 a b) (p496 a b)
theorem p498 : (c67 a b) = (c191 a b) := tc_sym (p497 a b)
theorem p499 : (c191 a b) = (c67 a b) := tc_sym (p498 a b)
theorem p500 : (c67 a b) = (c191 a b) := tc_sym (p499 a b)
theorem p501 : (c67 a b) * TCGen.eval a b TCGen.A = (c192 a b) := tc_cong a b (p500 a b) (p494 a b) rfl
theorem p502 : (c192 a b) * TCGen.eval a b TCGen.a = (c67 a b) := tc_inv a b (p501 a b)
theorem p503 : (c67 a b) = (c191 a b) := tc_sym (p499 a b)
theorem p504 : (c67 a b) * TCGen.eval a b TCGen.b = (c190 a b) := tc_cong a b (p503 a b) (p493 a b) rfl
theorem p505 : (c190 a b) * TCGen.eval a b TCGen.B = (c67 a b) := tc_inv a b (p504 a b)
theorem p506 : (c49 a b) * TCGen.eval a b TCGen.B = (c193 a b) := rfl
theorem p507 : (c193 a b) * TCGen.eval a b TCGen.b = (c49 a b) := tc_inv a b (p506 a b)
theorem p508 : (c193 a b) * TCGen.eval a b TCGen.a = (c194 a b) := rfl
theorem p510 : (c194 a b) * TCGen.eval a b TCGen.a = (c195 a b) := rfl
theorem p512 : (c195 a b) * TCGen.eval a b TCGen.B = (c196 a b) := rfl
theorem p514 : (c196 a b) * TCGen.eval a b TCGen.B = (c197 a b) := rfl
theorem p515 : (c197 a b) * TCGen.eval a b TCGen.b = (c196 a b) := tc_inv a b (p514 a b)
theorem p516 : (c197 a b) * TCGen.eval a b TCGen.a = (c198 a b) := rfl
theorem p517 : (c198 a b) * TCGen.eval a b TCGen.A = (c197 a b) := tc_inv a b (p516 a b)
theorem p518 : (c198 a b) * TCGen.eval a b TCGen.a = (c199 a b) := rfl
theorem p519 : (c199 a b) * TCGen.eval a b TCGen.A = (c198 a b) := tc_inv a b (p518 a b)
theorem p520 : (c199 a b) * TCGen.eval a b TCGen.B = (c200 a b) := rfl
theorem p521 : (c200 a b) * TCGen.eval a b TCGen.b = (c199 a b) := tc_inv a b (p520 a b)
theorem p522 : (c200 a b) * TCGen.eval a b TCGen.B = (c186 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p4 a b)) (p123 a b)) (p506 a b)) (p508 a b)) (p510 a b)) (p512 a b)) (p514 a b)) (p516 a b)) (p518 a b)) (p520 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p16 a b)) (p74 a b)) (p76 a b)) (p483 a b)) rfl
theorem p523 : (c186 a b) * TCGen.eval a b TCGen.b = (c200 a b) := tc_inv a b (p522 a b)
theorem p524 : (c18 a b) * TCGen.eval a b TCGen.B = (c201 a b) := rfl
theorem p525 : (c201 a b) * TCGen.eval a b TCGen.b = (c18 a b) := tc_inv a b (p524 a b)
theorem p526 : (c201 a b) * TCGen.eval a b TCGen.a = (c202 a b) := rfl
theorem p527 : (c202 a b) * TCGen.eval a b TCGen.A = (c201 a b) := tc_inv a b (p526 a b)
theorem p528 : (c202 a b) * TCGen.eval a b TCGen.b = (c203 a b) := rfl
theorem p529 : (c203 a b) * TCGen.eval a b TCGen.B = (c202 a b) := tc_inv a b (p528 a b)
theorem p530 : (c203 a b) * TCGen.eval a b TCGen.a = (c204 a b) := rfl
theorem p531 : (c204 a b) * TCGen.eval a b TCGen.A = (c203 a b) := tc_inv a b (p530 a b)
theorem p532 : (c204 a b) * TCGen.eval a b TCGen.B = (c205 a b) := rfl
theorem p533 : (c205 a b) * TCGen.eval a b TCGen.b = (c204 a b) := tc_inv a b (p532 a b)
theorem p534 : (c205 a b) * TCGen.eval a b TCGen.a = (c206 a b) := rfl
theorem p535 : (c206 a b) * TCGen.eval a b TCGen.A = (c205 a b) := tc_inv a b (p534 a b)
theorem p536 : (c206 a b) * TCGen.eval a b TCGen.b = (c207 a b) := rfl
theorem p537 : (c207 a b) * TCGen.eval a b TCGen.B = (c206 a b) := tc_inv a b (p536 a b)
theorem p538 : (c207 a b) * TCGen.eval a b TCGen.a = (c208 a b) := rfl
theorem p539 : (c208 a b) * TCGen.eval a b TCGen.A = (c207 a b) := tc_inv a b (p538 a b)
theorem p540 : (c208 a b) * TCGen.eval a b TCGen.B = (c209 a b) := rfl
theorem p541 : (c209 a b) * TCGen.eval a b TCGen.b = (c208 a b) := tc_inv a b (p540 a b)
theorem p542 : (c209 a b) * TCGen.eval a b TCGen.a = (c115 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p40 a b)) (p42 a b)) (p524 a b)) (p526 a b)) (p528 a b)) (p530 a b)) (p532 a b)) (p534 a b)) (p536 a b)) (p538 a b)) (p540 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p16 a b)) (p72 a b)) (p289 a b)) rfl
theorem p543 : (c115 a b) * TCGen.eval a b TCGen.A = (c209 a b) := tc_inv a b (p542 a b)
theorem p544 : (c190 a b) * TCGen.eval a b TCGen.a = (c210 a b) := rfl
theorem p545 : (c210 a b) * TCGen.eval a b TCGen.A = (c190 a b) := tc_inv a b (p544 a b)
theorem p546 : (c210 a b) * TCGen.eval a b TCGen.b = (c211 a b) := rfl
theorem p547 : (c211 a b) * TCGen.eval a b TCGen.B = (c210 a b) := tc_inv a b (p546 a b)
theorem p548 : (c211 a b) * TCGen.eval a b TCGen.A = (c212 a b) := rfl
theorem p549 : (c212 a b) * TCGen.eval a b TCGen.a = (c211 a b) := tc_inv a b (p548 a b)
theorem p550 : (c212 a b) * TCGen.eval a b TCGen.b = (c213 a b) := rfl
theorem p551 : (c213 a b) * TCGen.eval a b TCGen.B = (c212 a b) := tc_inv a b (p550 a b)
theorem p552 : (c213 a b) * TCGen.eval a b TCGen.a = (c214 a b) := rfl
theorem p553 : (c214 a b) * TCGen.eval a b TCGen.A = (c213 a b) := tc_inv a b (p552 a b)
theorem p554 : (c214 a b) * TCGen.eval a b TCGen.b = (c215 a b) := rfl
theorem p555 : (c215 a b) * TCGen.eval a b TCGen.B = (c214 a b) := tc_inv a b (p554 a b)
theorem p556 : (c215 a b) * TCGen.eval a b TCGen.A = (c216 a b) := rfl
theorem p557 : (c216 a b) * TCGen.eval a b TCGen.a = (c215 a b) := tc_inv a b (p556 a b)
theorem p558 : (c216 a b) * TCGen.eval a b TCGen.b = (c217 a b) := rfl
theorem p559 : (c217 a b) * TCGen.eval a b TCGen.B = (c216 a b) := tc_inv a b (p558 a b)
theorem p560 : (c217 a b) * TCGen.eval a b TCGen.a = (c14 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p40 a b)) (p165 a b)) (p504 a b)) (p544 a b)) (p546 a b)) (p548 a b)) (p550 a b)) (p552 a b)) (p554 a b)) (p556 a b)) (p558 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p28 a b)) (p30 a b)) (p32 a b)) rfl
theorem p561 : (c14 a b) * TCGen.eval a b TCGen.A = (c217 a b) := tc_inv a b (p560 a b)
theorem p562 : (c67 a b) * TCGen.eval a b TCGen.B = (c218 a b) := rfl
theorem p563 : (c218 a b) * TCGen.eval a b TCGen.b = (c67 a b) := tc_inv a b (p562 a b)
theorem p564 : (c218 a b) * TCGen.eval a b TCGen.a = (c219 a b) := rfl
theorem p565 : (c219 a b) * TCGen.eval a b TCGen.A = (c218 a b) := tc_inv a b (p564 a b)
theorem p566 : (c219 a b) * TCGen.eval a b TCGen.b = (c220 a b) := rfl
theorem p567 : (c220 a b) * TCGen.eval a b TCGen.B = (c219 a b) := tc_inv a b (p566 a b)
theorem p568 : (c220 a b) * TCGen.eval a b TCGen.A = (c221 a b) := rfl
theorem p569 : (c221 a b) * TCGen.eval a b TCGen.a = (c220 a b) := tc_inv a b (p568 a b)
theorem p570 : (c221 a b) * TCGen.eval a b TCGen.B = (c222 a b) := rfl
theorem p571 : (c222 a b) * TCGen.eval a b TCGen.b = (c221 a b) := tc_inv a b (p570 a b)
theorem p572 : (c222 a b) * TCGen.eval a b TCGen.a = (c223 a b) := rfl
theorem p573 : (c223 a b) * TCGen.eval a b TCGen.A = (c222 a b) := tc_inv a b (p572 a b)
theorem p574 : (c223 a b) * TCGen.eval a b TCGen.b = (c224 a b) := rfl
theorem p575 : (c224 a b) * TCGen.eval a b TCGen.B = (c223 a b) := tc_inv a b (p574 a b)
theorem p576 : (c224 a b) * TCGen.eval a b TCGen.A = (c225 a b) := rfl
theorem p577 : (c225 a b) * TCGen.eval a b TCGen.a = (c224 a b) := tc_inv a b (p576 a b)
theorem p578 : (c225 a b) * TCGen.eval a b TCGen.B = (c226 a b) := rfl
theorem p579 : (c226 a b) * TCGen.eval a b TCGen.b = (c225 a b) := tc_inv a b (p578 a b)
theorem p580 : (c226 a b) * TCGen.eval a b TCGen.a = (c96 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p40 a b)) (p165 a b)) (p562 a b)) (p564 a b)) (p566 a b)) (p568 a b)) (p570 a b)) (p572 a b)) (p574 a b)) (p576 a b)) (p578 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p16 a b)) (p18 a b)) (p247 a b)) rfl
theorem p581 : (c96 a b) * TCGen.eval a b TCGen.A = (c226 a b) := tc_inv a b (p580 a b)
theorem p582 : (c25 a b) * TCGen.eval a b TCGen.b = (c227 a b) := rfl
theorem p583 : (c227 a b) * TCGen.eval a b TCGen.B = (c25 a b) := tc_inv a b (p582 a b)
theorem p584 : (c227 a b) * TCGen.eval a b TCGen.b = (c228 a b) := rfl
theorem p585 : (c228 a b) * TCGen.eval a b TCGen.B = (c227 a b) := tc_inv a b (p584 a b)
theorem p586 : (c228 a b) * TCGen.eval a b TCGen.b = (c229 a b) := rfl
theorem p587 : (c229 a b) * TCGen.eval a b TCGen.B = (c228 a b) := tc_inv a b (p586 a b)
theorem p588 : (c229 a b) * TCGen.eval a b TCGen.a = (c230 a b) := rfl
theorem p590 : (c230 a b) * TCGen.eval a b TCGen.b = (c231 a b) := rfl
theorem p592 : (c231 a b) * TCGen.eval a b TCGen.b = (c115 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p40 a b)) (p187 a b)) (p382 a b)) (p58 a b)) (p582 a b)) (p584 a b)) (p586 a b)) (p588 a b)) (p590 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p28 a b)) (p90 a b)) (p75 a b)) (p72 a b)) (p289 a b)) rfl
theorem p593 : (c115 a b) * TCGen.eval a b TCGen.B = (c231 a b) := tc_inv a b (p592 a b)
theorem p594 : (c201 a b) * TCGen.eval a b TCGen.B = (c232 a b) := rfl
theorem p595 : (c232 a b) * TCGen.eval a b TCGen.b = (c201 a b) := tc_inv a b (p594 a b)
theorem p596 : (c232 a b) * TCGen.eval a b TCGen.B = (c233 a b) := rfl
theorem p597 : (c233 a b) * TCGen.eval a b TCGen.b = (c232 a b) := tc_inv a b (p596 a b)
theorem p598 : (c233 a b) * TCGen.eval a b TCGen.a = (c234 a b) := rfl
theorem p600 : (c234 a b) * TCGen.eval a b TCGen.B = (c235 a b) := rfl
theorem p602 : (c235 a b) * TCGen.eval a b TCGen.B = (c236 a b) := rfl
theorem p603 : (c236 a b) * TCGen.eval a b TCGen.b = (c235 a b) := tc_inv a b (p602 a b)
theorem p604 : (c236 a b) * TCGen.eval a b TCGen.B = (c35 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p2 a b)) (p56 a b)) (p383 a b)) (p188 a b)) (p42 a b)) (p524 a b)) (p594 a b)) (p596 a b)) (p598 a b)) (p600 a b)) (p602 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1 a b)) (p16 a b)) (p74 a b)) (p91 a b)) (p87 a b)) rfl
theorem p605 : (c35 a b) * TCGen.eval a b TCGen.b = (c236 a b) := tc_inv a b (p604 a b)
theorem p606 : (c70 a b) * TCGen.eval a b TCGen.a = (c237 a b) := rfl
theorem p607 : (c237 a b) * TCGen.eval a b TCGen.A = (c70 a b) := tc_inv a b (p606 a b)
theorem p609 : (c83 a b) * TCGen.eval a b TCGen.B = (c238 a b) := rfl
theorem p610 : (c238 a b) * TCGen.eval a b TCGen.b = (c83 a b) := tc_inv a b (p609 a b)
theorem p612 : (c70 a b) * TCGen.eval a b TCGen.B = (c239 a b) := rfl
theorem p613 : (c239 a b) * TCGen.eval a b TCGen.b = (c70 a b) := tc_inv a b (p612 a b)
theorem p615 : (c68 a b) * TCGen.eval a b TCGen.b = (c240 a b) := rfl
theorem p616 : (c240 a b) * TCGen.eval a b TCGen.B = (c68 a b) := tc_inv a b (p615 a b)
theorem p618 : (c85 a b) * TCGen.eval a b TCGen.b = (c241 a b) := rfl
theorem p619 : (c241 a b) * TCGen.eval a b TCGen.B = (c85 a b) := tc_inv a b (p618 a b)
theorem p621 : (c158 a b) * TCGen.eval a b TCGen.b = (c242 a b) := rfl
theorem p623 : (c242 a b) * TCGen.eval a b TCGen.a = (c243 a b) := rfl
theorem p625 : (c243 a b) * TCGen.eval a b TCGen.a = (c244 a b) := rfl
theorem p626 : (c244 a b) * TCGen.eval a b TCGen.A = (c243 a b) := tc_inv a b (p625 a b)
theorem p627 : (c244 a b) * TCGen.eval a b TCGen.b = (c177 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p6 a b)) (p8 a b)) (p116 a b)) (p410 a b)) (p621 a b)) (p623 a b)) (p625 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p56 a b)) (p207 a b)) (p459 a b)) rfl
theorem p628 : (c177 a b) * TCGen.eval a b TCGen.B = (c244 a b) := tc_inv a b (p627 a b)
theorem p629 : (c165 a b) * TCGen.eval a b TCGen.B = (c245 a b) := rfl
theorem p631 : (c245 a b) * TCGen.eval a b TCGen.a = (c246 a b) := rfl
theorem p633 : (c246 a b) * TCGen.eval a b TCGen.a = (c247 a b) := rfl
theorem p634 : (c247 a b) * TCGen.eval a b TCGen.A = (c246 a b) := tc_inv a b (p633 a b)
theorem p635 : (c247 a b) * TCGen.eval a b TCGen.B = (c192 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p6 a b)) (p15 a b)) (p120 a b)) (p426 a b)) (p629 a b)) (p631 a b)) (p633 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p40 a b)) (p165 a b)) (p501 a b)) rfl
theorem p636 : (c192 a b) * TCGen.eval a b TCGen.b = (c247 a b) := tc_inv a b (p635 a b)
theorem p637 : (c178 a b) * TCGen.eval a b TCGen.A = (c248 a b) := rfl
theorem p638 : (c248 a b) * TCGen.eval a b TCGen.a = (c178 a b) := tc_inv a b (p637 a b)
theorem p639 : (c248 a b) * TCGen.eval a b TCGen.a = (c193 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p126 a b)) (p442 a b)) (p443 a b)) (p464 a b)) (p637 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p123 a b)) (p484 a b)) (p485 a b)) (p506 a b)) rfl
theorem p640 : (c178 a b) = (c193 a b) := tc_col a b rfl (p638 a b) (p639 a b)
theorem p641 : (c193 a b) = (c178 a b) := tc_sym (p640 a b)
theorem p642 : (c178 a b) = (c193 a b) := tc_sym (p641 a b)
theorem p643 : (c179 a b) = (c194 a b) := tc_col a b (p642 a b) (p466 a b) (p508 a b)
theorem p644 : (c194 a b) = (c179 a b) := tc_sym (p643 a b)
theorem p645 : (c178 a b) = (c193 a b) := tc_sym (p641 a b)
theorem p646 : (c178 a b) * TCGen.eval a b TCGen.b = (c49 a b) := tc_cong a b (p645 a b) (p507 a b) rfl
theorem p647 : (c49 a b) * TCGen.eval a b TCGen.B = (c178 a b) := tc_inv a b (p646 a b)
theorem p648 : (c179 a b) = (c194 a b) := tc_sym (p644 a b)
theorem p649 : (c180 a b) = (c195 a b) := tc_col a b (p648 a b) (p468 a b) (p510 a b)
theorem p650 : (c195 a b) = (c180 a b) := tc_sym (p649 a b)
theorem p651 : (c180 a b) = (c195 a b) := tc_sym (p650 a b)
theorem p652 : (c180 a b) * TCGen.eval a b TCGen.B = (c196 a b) := tc_cong a b (p651 a b) (p512 a b) rfl
theorem p653 : (c196 a b) * TCGen.eval a b TCGen.b = (c180 a b) := tc_inv a b (p652 a b)
theorem p654 : (c179 a b) * TCGen.eval a b TCGen.b = (c249 a b) := rfl
theorem p655 : (c249 a b) * TCGen.eval a b TCGen.B = (c179 a b) := tc_inv a b (p654 a b)
theorem p656 : (c249 a b) * TCGen.eval a b TCGen.b = (c250 a b) := rfl
theorem p657 : (c250 a b) * TCGen.eval a b TCGen.B = (c249 a b) := tc_inv a b (p656 a b)
theorem p658 : (c250 a b) * TCGen.eval a b TCGen.a = (c251 a b) := rfl
theorem p659 : (c251 a b) * TCGen.eval a b TCGen.A = (c250 a b) := tc_inv a b (p658 a b)
theorem p660 : (c251 a b) * TCGen.eval a b TCGen.b = (c252 a b) := rfl
theorem p661 : (c252 a b) * TCGen.eval a b TCGen.B = (c251 a b) := tc_inv a b (p660 a b)
theorem p662 : (c252 a b) * TCGen.eval a b TCGen.b = (c149 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p126 a b)) (p464 a b)) (p466 a b)) (p654 a b)) (p656 a b)) (p658 a b)) (p660 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p56 a b)) (p383 a b)) (p373 a b)) rfl
theorem p663 : (c149 a b) * TCGen.eval a b TCGen.B = (c252 a b) := tc_inv a b (p662 a b)
theorem p664 : (c179 a b) * TCGen.eval a b TCGen.B = (c253 a b) := rfl
theorem p665 : (c253 a b) * TCGen.eval a b TCGen.b = (c179 a b) := tc_inv a b (p664 a b)
theorem p666 : (c253 a b) * TCGen.eval a b TCGen.B = (c254 a b) := rfl
theorem p667 : (c254 a b) * TCGen.eval a b TCGen.b = (c253 a b) := tc_inv a b (p666 a b)
theorem p668 : (c254 a b) * TCGen.eval a b TCGen.a = (c255 a b) := rfl
theorem p669 : (c255 a b) * TCGen.eval a b TCGen.A = (c254 a b) := tc_inv a b (p668 a b)
theorem p670 : (c255 a b) * TCGen.eval a b TCGen.B = (c256 a b) := rfl
theorem p671 : (c256 a b) * TCGen.eval a b TCGen.b = (c255 a b) := tc_inv a b (p670 a b)
theorem p672 : (c256 a b) * TCGen.eval a b TCGen.B = (c149 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p123 a b)) (p647 a b)) (p466 a b)) (p664 a b)) (p666 a b)) (p668 a b)) (p670 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p40 a b)) (p187 a b)) (p373 a b)) rfl
theorem p673 : (c149 a b) * TCGen.eval a b TCGen.b = (c256 a b) := tc_inv a b (p672 a b)
theorem p674 : (c137 a b) * TCGen.eval a b TCGen.a = (c257 a b) := rfl
theorem p675 : (c257 a b) * TCGen.eval a b TCGen.A = (c137 a b) := tc_inv a b (p674 a b)
theorem p676 : (c257 a b) * TCGen.eval a b TCGen.b = (c258 a b) := rfl
theorem p678 : (c258 a b) * TCGen.eval a b TCGen.a = (c259 a b) := rfl
theorem p680 : (c259 a b) * TCGen.eval a b TCGen.a = (c260 a b) := rfl
theorem p682 : (c260 a b) * TCGen.eval a b TCGen.a = (c261 a b) := rfl
theorem p683 : (c261 a b) * TCGen.eval a b TCGen.A = (c260 a b) := tc_inv a b (p682 a b)
theorem p684 : (c261 a b) * TCGen.eval a b TCGen.b = (c262 a b) := rfl
theorem p685 : (c262 a b) * TCGen.eval a b TCGen.B = (c261 a b) := tc_inv a b (p684 a b)
theorem p686 : (c262 a b) * TCGen.eval a b TCGen.a = (c177 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p6 a b)) (p0 a b)) (p16 a b)) (p18 a b)) (p340 a b)) (p674 a b)) (p676 a b)) (p678 a b)) (p680 a b)) (p682 a b)) (p684 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p56 a b)) (p207 a b)) (p459 a b)) rfl
theorem p687 : (c177 a b) * TCGen.eval a b TCGen.A = (c262 a b) := tc_inv a b (p686 a b)
theorem p688 : (c135 a b) * TCGen.eval a b TCGen.a = (c263 a b) := rfl
theorem p689 : (c263 a b) * TCGen.eval a b TCGen.A = (c135 a b) := tc_inv a b (p688 a b)
theorem p690 : (c263 a b) * TCGen.eval a b TCGen.B = (c264 a b) := rfl
theorem p692 : (c264 a b) * TCGen.eval a b TCGen.a = (c265 a b) := rfl
theorem p694 : (c265 a b) * TCGen.eval a b TCGen.a = (c266 a b) := rfl
theorem p696 : (c266 a b) * TCGen.eval a b TCGen.a = (c267 a b) := rfl
theorem p697 : (c267 a b) * TCGen.eval a b TCGen.A = (c266 a b) := tc_inv a b (p696 a b)
theorem p698 : (c267 a b) * TCGen.eval a b TCGen.B = (c268 a b) := rfl
theorem p699 : (c268 a b) * TCGen.eval a b TCGen.b = (c267 a b) := tc_inv a b (p698 a b)
theorem p700 : (c268 a b) * TCGen.eval a b TCGen.a = (c192 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p6 a b)) (p0 a b)) (p28 a b)) (p30 a b)) (p335 a b)) (p688 a b)) (p690 a b)) (p692 a b)) (p694 a b)) (p696 a b)) (p698 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p40 a b)) (p165 a b)) (p501 a b)) rfl
theorem p701 : (c192 a b) * TCGen.eval a b TCGen.A = (c268 a b) := tc_inv a b (p700 a b)
theorem p702 : (c46 a b) * TCGen.eval a b TCGen.b = (c269 a b) := rfl
theorem p703 : (c269 a b) * TCGen.eval a b TCGen.B = (c46 a b) := tc_inv a b (p702 a b)
theorem p704 : (c269 a b) * TCGen.eval a b TCGen.A = (c270 a b) := rfl
theorem p705 : (c270 a b) * TCGen.eval a b TCGen.a = (c269 a b) := tc_inv a b (p704 a b)
theorem p706 : (c269 a b) * TCGen.eval a b TCGen.a = (c271 a b) := rfl
theorem p708 : (c271 a b) * TCGen.eval a b TCGen.b = (c272 a b) := rfl
theorem p709 : (c272 a b) * TCGen.eval a b TCGen.B = (c271 a b) := tc_inv a b (p708 a b)
theorem p710 : (c272 a b) * TCGen.eval a b TCGen.A = (c273 a b) := rfl
theorem p711 : (c273 a b) * TCGen.eval a b TCGen.a = (c272 a b) := tc_inv a b (p710 a b)
theorem p712 : (c273 a b) * TCGen.eval a b TCGen.a = (c187 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p6 a b)) (p8 a b)) (p39 a b)) (p38 a b)) (p116 a b)) (p702 a b)) (p704 a b)) (p705 a b)) (p706 a b)) (p708 a b)) (p710 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p123 a b)) (p484 a b)) rfl
theorem p713 : (c272 a b) = (c187 a b) := tc_col a b rfl (p711 a b) (p712 a b)
theorem p714 : (c187 a b) = (c272 a b) := tc_sym (p713 a b)
theorem p715 : (c272 a b) = (c187 a b) := tc_sym (p714 a b)
theorem p716 : (c187 a b) = (c272 a b) := tc_sym (p715 a b)
theorem p717 : (c187 a b) * TCGen.eval a b TCGen.A = (c273 a b) := tc_cong a b (p716 a b) (p710 a b) rfl
theorem p719 : (c187 a b) = (c272 a b) := tc_sym (p715 a b)
theorem p720 : (c187 a b) * TCGen.eval a b TCGen.B = (c271 a b) := tc_cong a b (p719 a b) (p709 a b) rfl
theorem p722 : (c47 a b) * TCGen.eval a b TCGen.a = (c274 a b) := rfl
theorem p723 : (c274 a b) * TCGen.eval a b TCGen.A = (c47 a b) := tc_inv a b (p722 a b)
theorem p724 : (c274 a b) * TCGen.eval a b TCGen.b = (c275 a b) := rfl
theorem p726 : (c275 a b) * TCGen.eval a b TCGen.b = (c276 a b) := rfl
theorem p728 : (c276 a b) * TCGen.eval a b TCGen.a = (c277 a b) := rfl
theorem p730 : (c277 a b) * TCGen.eval a b TCGen.a = (c278 a b) := rfl
theorem p731 : (c278 a b) * TCGen.eval a b TCGen.A = (c277 a b) := tc_inv a b (p730 a b)
theorem p732 : (c278 a b) * TCGen.eval a b TCGen.b = (c279 a b) := rfl
theorem p734 : (c279 a b) * TCGen.eval a b TCGen.b = (c280 a b) := rfl
theorem p735 : (c280 a b) * TCGen.eval a b TCGen.B = (c279 a b) := tc_inv a b (p734 a b)
theorem p736 : (c280 a b) * TCGen.eval a b TCGen.a = (c149 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p6 a b)) (p8 a b)) (p10 a b)) (p118 a b)) (p722 a b)) (p724 a b)) (p726 a b)) (p728 a b)) (p730 a b)) (p732 a b)) (p734 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p56 a b)) (p383 a b)) (p373 a b)) rfl
theorem p737 : (c149 a b) * TCGen.eval a b TCGen.A = (c280 a b) := tc_inv a b (p736 a b)
theorem p738 : (c114 a b) * TCGen.eval a b TCGen.a = (c281 a b) := rfl
theorem p740 : (c281 a b) * TCGen.eval a b TCGen.B = (c282 a b) := rfl
theorem p741 : (c282 a b) * TCGen.eval a b TCGen.b = (c281 a b) := tc_inv a b (p740 a b)
theorem p742 : (c282 a b) * TCGen.eval a b TCGen.A = (c283 a b) := rfl
theorem p743 : (c283 a b) * TCGen.eval a b TCGen.a = (c282 a b) := tc_inv a b (p742 a b)
theorem p744 : (c283 a b) * TCGen.eval a b TCGen.a = (c172 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p6 a b)) (p15 a b)) (p27 a b)) (p26 a b)) (p120 a b)) (p288 a b)) (p286 a b)) (p285 a b)) (p738 a b)) (p740 a b)) (p742 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p126 a b)) (p442 a b)) rfl
theorem p745 : (c282 a b) = (c172 a b) := tc_col a b rfl (p743 a b) (p744 a b)
theorem p746 : (c172 a b) = (c282 a b) := tc_sym (p745 a b)
theorem p747 : (c282 a b) = (c172 a b) := tc_sym (p746 a b)
theorem p748 : (c172 a b) = (c282 a b) := tc_sym (p747 a b)
theorem p749 : (c172 a b) * TCGen.eval a b TCGen.A = (c283 a b) := tc_cong a b (p748 a b) (p742 a b) rfl
theorem p751 : (c172 a b) = (c282 a b) := tc_sym (p747 a b)
theorem p752 : (c172 a b) * TCGen.eval a b TCGen.b = (c281 a b) := tc_cong a b (p751 a b) (p741 a b) rfl
theorem p753 : (c281 a b) * TCGen.eval a b TCGen.B = (c172 a b) := tc_inv a b (p752 a b)
theorem p754 : (c274 a b) * TCGen.eval a b TCGen.B = (c284 a b) := rfl
theorem p756 : (c284 a b) * TCGen.eval a b TCGen.B = (c285 a b) := rfl
theorem p758 : (c285 a b) * TCGen.eval a b TCGen.a = (c286 a b) := rfl
theorem p760 : (c286 a b) * TCGen.eval a b TCGen.a = (c287 a b) := rfl
theorem p762 : (c287 a b) * TCGen.eval a b TCGen.B = (c288 a b) := rfl
theorem p764 : (c288 a b) * TCGen.eval a b TCGen.B = (c280 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p6 a b)) (p15 a b)) (p13 a b)) (p118 a b)) (p722 a b)) (p754 a b)) (p756 a b)) (p758 a b)) (p760 a b)) (p762 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p40 a b)) (p187 a b)) (p373 a b)) (p737 a b)) rfl
theorem p765 : (c280 a b) * TCGen.eval a b TCGen.b = (c288 a b) := tc_inv a b (p764 a b)
theorem p766 : (c51 a b) * TCGen.eval a b TCGen.B = (c289 a b) := rfl
theorem p767 : (c289 a b) * TCGen.eval a b TCGen.b = (c51 a b) := tc_inv a b (p766 a b)
theorem p768 : (c289 a b) * TCGen.eval a b TCGen.a = (c290 a b) := rfl
theorem p769 : (c290 a b) * TCGen.eval a b TCGen.A = (c289 a b) := tc_inv a b (p768 a b)
theorem p770 : (c290 a b) * TCGen.eval a b TCGen.b = (c291 a b) := rfl
theorem p771 : (c291 a b) * TCGen.eval a b TCGen.B = (c290 a b) := tc_inv a b (p770 a b)
theorem p772 : (c291 a b) * TCGen.eval a b TCGen.a = (c292 a b) := rfl
theorem p773 : (c292 a b) * TCGen.eval a b TCGen.A = (c291 a b) := tc_inv a b (p772 a b)
theorem p774 : (c292 a b) * TCGen.eval a b TCGen.B = (c293 a b) := rfl
theorem p775 : (c293 a b) * TCGen.eval a b TCGen.b = (c292 a b) := tc_inv a b (p774 a b)
theorem p776 : (c293 a b) * TCGen.eval a b TCGen.a = (c294 a b) := rfl
theorem p777 : (c294 a b) * TCGen.eval a b TCGen.A = (c293 a b) := tc_inv a b (p776 a b)
theorem p778 : (c294 a b) * TCGen.eval a b TCGen.b = (c295 a b) := rfl
theorem p779 : (c295 a b) * TCGen.eval a b TCGen.B = (c294 a b) := tc_inv a b (p778 a b)
theorem p780 : (c295 a b) * TCGen.eval a b TCGen.a = (c296 a b) := rfl
theorem p781 : (c296 a b) * TCGen.eval a b TCGen.A = (c295 a b) := tc_inv a b (p780 a b)
theorem p782 : (c296 a b) * TCGen.eval a b TCGen.B = (c297 a b) := rfl
theorem p783 : (c297 a b) * TCGen.eval a b TCGen.b = (c296 a b) := tc_inv a b (p782 a b)
theorem p784 : (c297 a b) * TCGen.eval a b TCGen.a = (c218 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p126 a b)) (p129 a b)) (p766 a b)) (p768 a b)) (p770 a b)) (p772 a b)) (p774 a b)) (p776 a b)) (p778 a b)) (p780 a b)) (p782 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p40 a b)) (p165 a b)) (p562 a b)) rfl
theorem p785 : (c218 a b) * TCGen.eval a b TCGen.A = (c297 a b) := tc_inv a b (p784 a b)
theorem p786 : (c281 a b) * TCGen.eval a b TCGen.a = (c298 a b) := rfl
theorem p788 : (c298 a b) * TCGen.eval a b TCGen.b = (c299 a b) := rfl
theorem p790 : (c299 a b) * TCGen.eval a b TCGen.A = (c300 a b) := rfl
theorem p791 : (c300 a b) * TCGen.eval a b TCGen.a = (c299 a b) := tc_inv a b (p790 a b)
theorem p792 : (c300 a b) * TCGen.eval a b TCGen.b = (c301 a b) := rfl
theorem p793 : (c301 a b) * TCGen.eval a b TCGen.B = (c300 a b) := tc_inv a b (p792 a b)
theorem p794 : (c301 a b) * TCGen.eval a b TCGen.a = (c302 a b) := rfl
theorem p795 : (c302 a b) * TCGen.eval a b TCGen.A = (c301 a b) := tc_inv a b (p794 a b)
theorem p796 : (c302 a b) * TCGen.eval a b TCGen.b = (c303 a b) := rfl
theorem p797 : (c303 a b) * TCGen.eval a b TCGen.B = (c302 a b) := tc_inv a b (p796 a b)
theorem p798 : (c303 a b) * TCGen.eval a b TCGen.A = (c304 a b) := rfl
theorem p799 : (c304 a b) * TCGen.eval a b TCGen.a = (c303 a b) := tc_inv a b (p798 a b)
theorem p800 : (c304 a b) * TCGen.eval a b TCGen.b = (c84 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p126 a b)) (p442 a b)) (p752 a b)) (p786 a b)) (p788 a b)) (p790 a b)) (p792 a b)) (p794 a b)) (p796 a b)) (p798 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p56 a b)) (p58 a b)) (p209 a b)) (p211 a b)) rfl
theorem p801 : (c84 a b) * TCGen.eval a b TCGen.B = (c304 a b) := tc_inv a b (p800 a b)
theorem p802 : (c172 a b) * TCGen.eval a b TCGen.B = (c305 a b) := rfl
theorem p804 : (c305 a b) * TCGen.eval a b TCGen.a = (c306 a b) := rfl
theorem p805 : (c306 a b) * TCGen.eval a b TCGen.A = (c305 a b) := tc_inv a b (p804 a b)
theorem p806 : (c306 a b) * TCGen.eval a b TCGen.b = (c307 a b) := rfl
theorem p807 : (c307 a b) * TCGen.eval a b TCGen.B = (c306 a b) := tc_inv a b (p806 a b)
theorem p808 : (c307 a b) * TCGen.eval a b TCGen.A = (c308 a b) := rfl
theorem p809 : (c308 a b) * TCGen.eval a b TCGen.a = (c307 a b) := tc_inv a b (p808 a b)
theorem p810 : (c308 a b) * TCGen.eval a b TCGen.B = (c309 a b) := rfl
theorem p812 : (c309 a b) * TCGen.eval a b TCGen.a = (c310 a b) := rfl
theorem p814 : (c310 a b) * TCGen.eval a b TCGen.b = (c311 a b) := rfl
theorem p815 : (c311 a b) * TCGen.eval a b TCGen.B = (c310 a b) := tc_inv a b (p814 a b)
theorem p816 : (c311 a b) * TCGen.eval a b TCGen.A = (c312 a b) := rfl
theorem p817 : (c312 a b) * TCGen.eval a b TCGen.a = (c311 a b) := tc_inv a b (p816 a b)
theorem p818 : (c312 a b) * TCGen.eval a b TCGen.B = (c313 a b) := rfl
theorem p819 : (c313 a b) * TCGen.eval a b TCGen.b = (c312 a b) := tc_inv a b (p818 a b)
theorem p820 : (c313 a b) * TCGen.eval a b TCGen.a = (c201 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p126 a b)) (p442 a b)) (p802 a b)) (p804 a b)) (p806 a b)) (p808 a b)) (p810 a b)) (p812 a b)) (p814 a b)) (p816 a b)) (p818 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p40 a b)) (p42 a b)) (p524 a b)) rfl
theorem p821 : (c201 a b) * TCGen.eval a b TCGen.A = (c313 a b) := tc_inv a b (p820 a b)
theorem p822 : (c59 a b) * TCGen.eval a b TCGen.b = (c314 a b) := rfl
theorem p823 : (c314 a b) * TCGen.eval a b TCGen.B = (c59 a b) := tc_inv a b (p822 a b)
theorem p824 : (c314 a b) * TCGen.eval a b TCGen.b = (c315 a b) := rfl
theorem p825 : (c315 a b) * TCGen.eval a b TCGen.B = (c314 a b) := tc_inv a b (p824 a b)
theorem p826 : (c315 a b) * TCGen.eval a b TCGen.b = (c316 a b) := rfl
theorem p827 : (c316 a b) * TCGen.eval a b TCGen.B = (c315 a b) := tc_inv a b (p826 a b)
theorem p828 : (c316 a b) * TCGen.eval a b TCGen.a = (c317 a b) := rfl
theorem p829 : (c317 a b) * TCGen.eval a b TCGen.A = (c316 a b) := tc_inv a b (p828 a b)
theorem p830 : (c317 a b) * TCGen.eval a b TCGen.b = (c318 a b) := rfl
theorem p831 : (c318 a b) * TCGen.eval a b TCGen.B = (c317 a b) := tc_inv a b (p830 a b)
theorem p832 : (c318 a b) * TCGen.eval a b TCGen.b = (c218 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p126 a b)) (p464 a b)) (p646 a b)) (p147 a b)) (p822 a b)) (p824 a b)) (p826 a b)) (p828 a b)) (p830 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p56 a b)) (p383 a b)) (p188 a b)) (p165 a b)) (p562 a b)) rfl
theorem p833 : (c218 a b) * TCGen.eval a b TCGen.B = (c318 a b) := tc_inv a b (p832 a b)
theorem p834 : (c289 a b) * TCGen.eval a b TCGen.B = (c319 a b) := rfl
theorem p835 : (c319 a b) * TCGen.eval a b TCGen.b = (c289 a b) := tc_inv a b (p834 a b)
theorem p836 : (c319 a b) * TCGen.eval a b TCGen.B = (c320 a b) := rfl
theorem p837 : (c320 a b) * TCGen.eval a b TCGen.b = (c319 a b) := tc_inv a b (p836 a b)
theorem p838 : (c320 a b) * TCGen.eval a b TCGen.a = (c321 a b) := rfl
theorem p839 : (c321 a b) * TCGen.eval a b TCGen.A = (c320 a b) := tc_inv a b (p838 a b)
theorem p840 : (c321 a b) * TCGen.eval a b TCGen.B = (c322 a b) := rfl
theorem p841 : (c322 a b) * TCGen.eval a b TCGen.b = (c321 a b) := tc_inv a b (p840 a b)
theorem p842 : (c322 a b) * TCGen.eval a b TCGen.B = (c323 a b) := rfl
theorem p843 : (c323 a b) * TCGen.eval a b TCGen.b = (c322 a b) := tc_inv a b (p842 a b)
theorem p844 : (c323 a b) * TCGen.eval a b TCGen.B = (c82 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p4 a b)) (p123 a b)) (p647 a b)) (p465 a b)) (p129 a b)) (p766 a b)) (p834 a b)) (p836 a b)) (p838 a b)) (p840 a b)) (p842 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2 a b)) (p40 a b)) (p187 a b)) (p382 a b)) (p207 a b)) rfl
theorem p845 : (c82 a b) * TCGen.eval a b TCGen.b = (c323 a b) := tc_inv a b (p844 a b)
theorem p846 : (c175 a b) * TCGen.eval a b TCGen.a = (c324 a b) := rfl
theorem p847 : (c324 a b) * TCGen.eval a b TCGen.A = (c175 a b) := tc_inv a b (p846 a b)
theorem p849 : (c188 a b) * TCGen.eval a b TCGen.B = (c325 a b) := rfl
theorem p850 : (c325 a b) * TCGen.eval a b TCGen.b = (c188 a b) := tc_inv a b (p849 a b)
theorem p852 : (c175 a b) * TCGen.eval a b TCGen.B = (c326 a b) := rfl
theorem p853 : (c326 a b) * TCGen.eval a b TCGen.b = (c175 a b) := tc_inv a b (p852 a b)
theorem p855 : (c173 a b) * TCGen.eval a b TCGen.b = (c327 a b) := rfl
theorem p856 : (c327 a b) * TCGen.eval a b TCGen.B = (c173 a b) := tc_inv a b (p855 a b)
theorem p858 : (c190 a b) * TCGen.eval a b TCGen.b = (c328 a b) := rfl
theorem p859 : (c328 a b) * TCGen.eval a b TCGen.B = (c190 a b) := tc_inv a b (p858 a b)
theorem p861 : (c137 a b) * TCGen.eval a b TCGen.b = (c329 a b) := rfl
theorem p863 : (c329 a b) * TCGen.eval a b TCGen.a = (c330 a b) := rfl
theorem p865 : (c330 a b) * TCGen.eval a b TCGen.a = (c331 a b) := rfl
theorem p866 : (c331 a b) * TCGen.eval a b TCGen.A = (c330 a b) := tc_inv a b (p865 a b)
theorem p867 : (c331 a b) * TCGen.eval a b TCGen.b = (c273 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p6 a b)) (p0 a b)) (p16 a b)) (p18 a b)) (p340 a b)) (p861 a b)) (p863 a b)) (p865 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p123 a b)) (p484 a b)) (p717 a b)) rfl
theorem p868 : (c273 a b) * TCGen.eval a b TCGen.B = (c331 a b) := tc_inv a b (p867 a b)
theorem p869 : (c135 a b) * TCGen.eval a b TCGen.B = (c332 a b) := rfl
theorem p871 : (c332 a b) * TCGen.eval a b TCGen.a = (c333 a b) := rfl
theorem p873 : (c333 a b) * TCGen.eval a b TCGen.a = (c334 a b) := rfl
theorem p874 : (c334 a b) * TCGen.eval a b TCGen.A = (c333 a b) := tc_inv a b (p873 a b)
theorem p875 : (c334 a b) * TCGen.eval a b TCGen.B = (c283 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p6 a b)) (p0 a b)) (p28 a b)) (p30 a b)) (p335 a b)) (p869 a b)) (p871 a b)) (p873 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p126 a b)) (p442 a b)) (p749 a b)) rfl
theorem p876 : (c283 a b) * TCGen.eval a b TCGen.b = (c334 a b) := tc_inv a b (p875 a b)
theorem p877 : (c47 a b) * TCGen.eval a b TCGen.b = (c335 a b) := rfl
theorem p878 : (c335 a b) * TCGen.eval a b TCGen.B = (c47 a b) := tc_inv a b (p877 a b)
theorem p879 : (c335 a b) * TCGen.eval a b TCGen.b = (c336 a b) := rfl
theorem p880 : (c336 a b) * TCGen.eval a b TCGen.B = (c335 a b) := tc_inv a b (p879 a b)
theorem p881 : (c336 a b) * TCGen.eval a b TCGen.a = (c337 a b) := rfl
theorem p882 : (c337 a b) * TCGen.eval a b TCGen.A = (c336 a b) := tc_inv a b (p881 a b)
theorem p883 : (c337 a b) * TCGen.eval a b TCGen.b = (c338 a b) := rfl
theorem p884 : (c338 a b) * TCGen.eval a b TCGen.B = (c337 a b) := tc_inv a b (p883 a b)
theorem p885 : (c338 a b) * TCGen.eval a b TCGen.b = (c248 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p6 a b)) (p8 a b)) (p10 a b)) (p118 a b)) (p877 a b)) (p879 a b)) (p881 a b)) (p883 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p123 a b)) (p647 a b)) (p637 a b)) rfl
theorem p886 : (c248 a b) * TCGen.eval a b TCGen.B = (c338 a b) := tc_inv a b (p885 a b)
theorem p887 : (c47 a b) * TCGen.eval a b TCGen.B = (c339 a b) := rfl
theorem p888 : (c339 a b) * TCGen.eval a b TCGen.b = (c47 a b) := tc_inv a b (p887 a b)
theorem p889 : (c339 a b) * TCGen.eval a b TCGen.B = (c340 a b) := rfl
theorem p890 : (c340 a b) * TCGen.eval a b TCGen.b = (c339 a b) := tc_inv a b (p889 a b)
theorem p891 : (c340 a b) * TCGen.eval a b TCGen.a = (c341 a b) := rfl
theorem p893 : (c341 a b) * TCGen.eval a b TCGen.B = (c342 a b) := rfl
theorem p895 : (c342 a b) * TCGen.eval a b TCGen.B = (c248 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p6 a b)) (p15 a b)) (p13 a b)) (p118 a b)) (p887 a b)) (p889 a b)) (p891 a b)) (p893 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p126 a b)) (p464 a b)) (p637 a b)) rfl
theorem p896 : (c248 a b) * TCGen.eval a b TCGen.b = (c342 a b) := tc_inv a b (p895 a b)
theorem p897 : (c19 a b) * TCGen.eval a b TCGen.a = (c343 a b) := rfl
theorem p898 : (c343 a b) * TCGen.eval a b TCGen.A = (c19 a b) := tc_inv a b (p897 a b)
theorem p899 : (c343 a b) * TCGen.eval a b TCGen.b = (c344 a b) := rfl
theorem p901 : (c344 a b) * TCGen.eval a b TCGen.a = (c345 a b) := rfl
theorem p903 : (c345 a b) * TCGen.eval a b TCGen.a = (c346 a b) := rfl
theorem p905 : (c346 a b) * TCGen.eval a b TCGen.a = (c347 a b) := rfl
theorem p906 : (c347 a b) * TCGen.eval a b TCGen.A = (c346 a b) := tc_inv a b (p905 a b)
theorem p907 : (c347 a b) * TCGen.eval a b TCGen.b = (c348 a b) := rfl
theorem p908 : (c348 a b) * TCGen.eval a b TCGen.B = (c347 a b) := tc_inv a b (p907 a b)
theorem p909 : (c348 a b) * TCGen.eval a b TCGen.a = (c273 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p6 a b)) (p0 a b)) (p2 a b)) (p40 a b)) (p42 a b)) (p44 a b)) (p897 a b)) (p899 a b)) (p901 a b)) (p903 a b)) (p905 a b)) (p907 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p123 a b)) (p484 a b)) (p717 a b)) rfl
theorem p910 : (c273 a b) * TCGen.eval a b TCGen.A = (c348 a b) := tc_inv a b (p909 a b)
theorem p911 : (c26 a b) * TCGen.eval a b TCGen.a = (c349 a b) := rfl
theorem p912 : (c349 a b) * TCGen.eval a b TCGen.A = (c26 a b) := tc_inv a b (p911 a b)
theorem p913 : (c349 a b) * TCGen.eval a b TCGen.B = (c350 a b) := rfl
theorem p915 : (c350 a b) * TCGen.eval a b TCGen.a = (c351 a b) := rfl
theorem p917 : (c351 a b) * TCGen.eval a b TCGen.a = (c352 a b) := rfl
theorem p919 : (c352 a b) * TCGen.eval a b TCGen.a = (c353 a b) := rfl
theorem p920 : (c353 a b) * TCGen.eval a b TCGen.A = (c352 a b) := tc_inv a b (p919 a b)
theorem p921 : (c353 a b) * TCGen.eval a b TCGen.B = (c354 a b) := rfl
theorem p922 : (c354 a b) * TCGen.eval a b TCGen.b = (c353 a b) := tc_inv a b (p921 a b)
theorem p923 : (c354 a b) * TCGen.eval a b TCGen.a = (c283 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p6 a b)) (p0 a b)) (p2 a b)) (p56 a b)) (p58 a b)) (p60 a b)) (p911 a b)) (p913 a b)) (p915 a b)) (p917 a b)) (p919 a b)) (p921 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p126 a b)) (p442 a b)) (p749 a b)) rfl
theorem p924 : (c283 a b) * TCGen.eval a b TCGen.A = (c354 a b) := tc_inv a b (p923 a b)
theorem p925 : (c9 a b) * TCGen.eval a b TCGen.A = (c355 a b) := rfl
theorem p926 : (c355 a b) * TCGen.eval a b TCGen.a = (c9 a b) := tc_inv a b (p925 a b)
theorem p928 : (c36 a b) * TCGen.eval a b TCGen.a = (c356 a b) := rfl
theorem p929 : (c356 a b) * TCGen.eval a b TCGen.A = (c36 a b) := tc_inv a b (p928 a b)
theorem p930 : (c356 a b) * TCGen.eval a b TCGen.b = (c357 a b) := rfl
theorem p932 : (c357 a b) * TCGen.eval a b TCGen.b = (c358 a b) := rfl
theorem p934 : (c358 a b) * TCGen.eval a b TCGen.a = (c359 a b) := rfl
theorem p936 : (c359 a b) * TCGen.eval a b TCGen.a = (c360 a b) := rfl
theorem p937 : (c360 a b) * TCGen.eval a b TCGen.A = (c359 a b) := tc_inv a b (p936 a b)
theorem p938 : (c360 a b) * TCGen.eval a b TCGen.b = (c361 a b) := rfl
theorem p940 : (c361 a b) * TCGen.eval a b TCGen.b = (c362 a b) := rfl
theorem p941 : (c362 a b) * TCGen.eval a b TCGen.B = (c361 a b) := tc_inv a b (p940 a b)
theorem p942 : (c362 a b) * TCGen.eval a b TCGen.a = (c248 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p6 a b)) (p0 a b)) (p16 a b)) (p74 a b)) (p92 a b)) (p928 a b)) (p930 a b)) (p932 a b)) (p934 a b)) (p936 a b)) (p938 a b)) (p940 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p123 a b)) (p647 a b)) (p637 a b)) rfl
theorem p943 : (c248 a b) * TCGen.eval a b TCGen.A = (c362 a b) := tc_inv a b (p942 a b)
theorem p944 : (c356 a b) * TCGen.eval a b TCGen.B = (c363 a b) := rfl
theorem p946 : (c363 a b) * TCGen.eval a b TCGen.B = (c364 a b) := rfl
theorem p948 : (c364 a b) * TCGen.eval a b TCGen.a = (c365 a b) := rfl
theorem p950 : (c365 a b) * TCGen.eval a b TCGen.a = (c366 a b) := rfl
theorem p952 : (c366 a b) * TCGen.eval a b TCGen.B = (c367 a b) := rfl
theorem p954 : (c367 a b) * TCGen.eval a b TCGen.B = (c362 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p6 a b)) (p0 a b)) (p28 a b)) (p90 a b)) (p92 a b)) (p928 a b)) (p944 a b)) (p946 a b)) (p948 a b)) (p950 a b)) (p952 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p126 a b)) (p464 a b)) (p637 a b)) (p943 a b)) rfl
theorem p955 : (c362 a b) * TCGen.eval a b TCGen.b = (c367 a b) := tc_inv a b (p954 a b)
theorem p956 : (c124 a b) * TCGen.eval a b TCGen.a = (c368 a b) := rfl
theorem p957 : (c368 a b) * TCGen.eval a b TCGen.A = (c124 a b) := tc_inv a b (p956 a b)
theorem p958 : (c368 a b) * TCGen.eval a b TCGen.b = (c369 a b) := rfl
theorem p959 : (c369 a b) * TCGen.eval a b TCGen.B = (c368 a b) := tc_inv a b (p958 a b)
theorem p960 : (c369 a b) * TCGen.eval a b TCGen.a = (c370 a b) := rfl
theorem p961 : (c370 a b) * TCGen.eval a b TCGen.A = (c369 a b) := tc_inv a b (p960 a b)
theorem p962 : (c370 a b) * TCGen.eval a b TCGen.B = (c371 a b) := rfl
theorem p963 : (c371 a b) * TCGen.eval a b TCGen.b = (c370 a b) := tc_inv a b (p962 a b)
theorem p964 : (c371 a b) * TCGen.eval a b TCGen.a = (c372 a b) := rfl
theorem p965 : (c372 a b) * TCGen.eval a b TCGen.A = (c371 a b) := tc_inv a b (p964 a b)
theorem p966 : (c372 a b) * TCGen.eval a b TCGen.b = (c373 a b) := rfl
theorem p967 : (c373 a b) * TCGen.eval a b TCGen.B = (c372 a b) := tc_inv a b (p966 a b)
theorem p968 : (c373 a b) * TCGen.eval a b TCGen.a = (c374 a b) := rfl
theorem p969 : (c374 a b) * TCGen.eval a b TCGen.A = (c373 a b) := tc_inv a b (p968 a b)
theorem p970 : (c374 a b) * TCGen.eval a b TCGen.B = (c375 a b) := rfl
theorem p971 : (c375 a b) * TCGen.eval a b TCGen.b = (c374 a b) := tc_inv a b (p970 a b)
theorem p972 : (c375 a b) * TCGen.eval a b TCGen.a = (c305 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p6 a b)) (p8 a b)) (p116 a b)) (p310 a b)) (p956 a b)) (p958 a b)) (p960 a b)) (p962 a b)) (p964 a b)) (p966 a b)) (p968 a b)) (p970 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p126 a b)) (p442 a b)) (p802 a b)) rfl
theorem p973 : (c305 a b) * TCGen.eval a b TCGen.A = (c375 a b) := tc_inv a b (p972 a b)
theorem p974 : (c136 a b) * TCGen.eval a b TCGen.b = (c376 a b) := rfl
theorem p975 : (c376 a b) * TCGen.eval a b TCGen.B = (c136 a b) := tc_inv a b (p974 a b)
theorem p976 : (c376 a b) * TCGen.eval a b TCGen.A = (c377 a b) := rfl
theorem p977 : (c377 a b) * TCGen.eval a b TCGen.a = (c376 a b) := tc_inv a b (p976 a b)
theorem p978 : (c377 a b) * TCGen.eval a b TCGen.b = (c378 a b) := rfl
theorem p979 : (c378 a b) * TCGen.eval a b TCGen.B = (c377 a b) := tc_inv a b (p978 a b)
theorem p980 : (c378 a b) * TCGen.eval a b TCGen.a = (c379 a b) := rfl
theorem p981 : (c379 a b) * TCGen.eval a b TCGen.A = (c378 a b) := tc_inv a b (p980 a b)
theorem p982 : (c379 a b) * TCGen.eval a b TCGen.b = (c380 a b) := rfl
theorem p983 : (c380 a b) * TCGen.eval a b TCGen.B = (c379 a b) := tc_inv a b (p982 a b)
theorem p984 : (c380 a b) * TCGen.eval a b TCGen.A = (c381 a b) := rfl
theorem p985 : (c381 a b) * TCGen.eval a b TCGen.a = (c380 a b) := tc_inv a b (p984 a b)
theorem p986 : (c381 a b) * TCGen.eval a b TCGen.b = (c189 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p6 a b)) (p8 a b)) (p39 a b)) (p37 a b)) (p337 a b)) (p974 a b)) (p976 a b)) (p978 a b)) (p980 a b)) (p982 a b)) (p984 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p123 a b)) (p147 a b)) (p486 a b)) (p488 a b)) rfl
theorem p987 : (c189 a b) * TCGen.eval a b TCGen.B = (c381 a b) := tc_inv a b (p986 a b)
theorem p988 : (c105 a b) * TCGen.eval a b TCGen.a = (c382 a b) := rfl
theorem p989 : (c382 a b) * TCGen.eval a b TCGen.A = (c105 a b) := tc_inv a b (p988 a b)
theorem p990 : (c382 a b) * TCGen.eval a b TCGen.b = (c383 a b) := rfl
theorem p991 : (c383 a b) * TCGen.eval a b TCGen.B = (c382 a b) := tc_inv a b (p990 a b)
theorem p992 : (c383 a b) * TCGen.eval a b TCGen.A = (c384 a b) := rfl
theorem p993 : (c384 a b) * TCGen.eval a b TCGen.a = (c383 a b) := tc_inv a b (p992 a b)
theorem p994 : (c384 a b) * TCGen.eval a b TCGen.B = (c385 a b) := rfl
theorem p995 : (c385 a b) * TCGen.eval a b TCGen.b = (c384 a b) := tc_inv a b (p994 a b)
theorem p996 : (c385 a b) * TCGen.eval a b TCGen.a = (c386 a b) := rfl
theorem p997 : (c386 a b) * TCGen.eval a b TCGen.A = (c385 a b) := tc_inv a b (p996 a b)
theorem p998 : (c386 a b) * TCGen.eval a b TCGen.b = (c387 a b) := rfl
theorem p999 : (c387 a b) * TCGen.eval a b TCGen.B = (c386 a b) := tc_inv a b (p998 a b)
theorem p1000 : (c387 a b) * TCGen.eval a b TCGen.A = (c388 a b) := rfl
theorem p1001 : (c388 a b) * TCGen.eval a b TCGen.a = (c387 a b) := tc_inv a b (p1000 a b)
theorem p1002 : (c388 a b) * TCGen.eval a b TCGen.B = (c389 a b) := rfl
theorem p1003 : (c389 a b) * TCGen.eval a b TCGen.b = (c388 a b) := tc_inv a b (p1002 a b)
theorem p1004 : (c389 a b) * TCGen.eval a b TCGen.a = (c289 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p6 a b)) (p8 a b)) (p39 a b)) (p268 a b)) (p988 a b)) (p990 a b)) (p992 a b)) (p994 a b)) (p996 a b)) (p998 a b)) (p1000 a b)) (p1002 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p126 a b)) (p129 a b)) (p766 a b)) rfl
theorem p1005 : (c289 a b) * TCGen.eval a b TCGen.A = (c389 a b) := tc_inv a b (p1004 a b)
theorem p1006 : (c48 a b) * TCGen.eval a b TCGen.b = (c390 a b) := rfl
theorem p1007 : (c390 a b) * TCGen.eval a b TCGen.B = (c48 a b) := tc_inv a b (p1006 a b)
theorem p1008 : (c390 a b) * TCGen.eval a b TCGen.b = (c391 a b) := rfl
theorem p1009 : (c391 a b) * TCGen.eval a b TCGen.B = (c390 a b) := tc_inv a b (p1008 a b)
theorem p1010 : (c391 a b) * TCGen.eval a b TCGen.b = (c392 a b) := rfl
theorem p1011 : (c392 a b) * TCGen.eval a b TCGen.B = (c391 a b) := tc_inv a b (p1010 a b)
theorem p1012 : (c392 a b) * TCGen.eval a b TCGen.a = (c393 a b) := rfl
theorem p1014 : (c393 a b) * TCGen.eval a b TCGen.b = (c394 a b) := rfl
theorem p1016 : (c394 a b) * TCGen.eval a b TCGen.b = (c305 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p6 a b)) (p8 a b)) (p10 a b)) (p12 a b)) (p120 a b)) (p1006 a b)) (p1008 a b)) (p1010 a b)) (p1012 a b)) (p1014 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p123 a b)) (p647 a b)) (p465 a b)) (p442 a b)) (p802 a b)) rfl
theorem p1017 : (c305 a b) * TCGen.eval a b TCGen.B = (c394 a b) := tc_inv a b (p1016 a b)
theorem p1018 : (c124 a b) * TCGen.eval a b TCGen.B = (c395 a b) := rfl
theorem p1019 : (c395 a b) * TCGen.eval a b TCGen.b = (c124 a b) := tc_inv a b (p1018 a b)
theorem p1020 : (c395 a b) * TCGen.eval a b TCGen.B = (c396 a b) := rfl
theorem p1021 : (c396 a b) * TCGen.eval a b TCGen.b = (c395 a b) := tc_inv a b (p1020 a b)
theorem p1022 : (c396 a b) * TCGen.eval a b TCGen.a = (c397 a b) := rfl
theorem p1024 : (c397 a b) * TCGen.eval a b TCGen.B = (c398 a b) := rfl
theorem p1026 : (c398 a b) * TCGen.eval a b TCGen.B = (c399 a b) := rfl
theorem p1027 : (c399 a b) * TCGen.eval a b TCGen.b = (c398 a b) := tc_inv a b (p1026 a b)
theorem p1028 : (c399 a b) * TCGen.eval a b TCGen.B = (c187 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p6 a b)) (p15 a b)) (p13 a b)) (p11 a b)) (p116 a b)) (p310 a b)) (p1018 a b)) (p1020 a b)) (p1022 a b)) (p1024 a b)) (p1026 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3 a b)) (p126 a b)) (p464 a b)) (p646 a b)) (p484 a b)) rfl
theorem p1029 : (c187 a b) * TCGen.eval a b TCGen.b = (c399 a b) := tc_inv a b (p1028 a b)
theorem p1030 : (c271 a b) * TCGen.eval a b TCGen.a = (c400 a b) := rfl
theorem p1033 : (c114 a b) * TCGen.eval a b TCGen.B = (c401 a b) := rfl
theorem p1036 : (c271 a b) * TCGen.eval a b TCGen.B = (c402 a b) := rfl
theorem p1037 : (c402 a b) * TCGen.eval a b TCGen.b = (c271 a b) := tc_inv a b (p1036 a b)
theorem p1039 : (c269 a b) * TCGen.eval a b TCGen.b = (c403 a b) := rfl
theorem p1042 : (c281 a b) * TCGen.eval a b TCGen.b = (c404 a b) := rfl
theorem p1043 : (c404 a b) * TCGen.eval a b TCGen.B = (c281 a b) := tc_inv a b (p1042 a b)
theorem p1045 : (c159 a b) * TCGen.eval a b TCGen.a = (c4 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p410 a b)) (p412 a b)) (path_nil a b (c4 a b)) rfl
theorem p1046 : (c159 a b) = (c16 a b) := tc_col_i a b (p1045 a b) (p39 a b) rfl
theorem p1047 : (c16 a b) = (c159 a b) := tc_sym (p1046 a b)
theorem p1048 : (c159 a b) = (c16 a b) := tc_sym (p1047 a b)
theorem p1049 : (c16 a b) = (c159 a b) := tc_sym (p1048 a b)
theorem p1050 : (c30 a b) = (c158 a b) := tc_col a b (p1049 a b) (p71 a b) (p413 a b)
theorem p1051 : (c158 a b) = (c30 a b) := tc_sym (p1050 a b)
theorem p1052 : (c16 a b) = (c159 a b) := tc_sym (p1048 a b)
theorem p1053 : (c15 a b) = (c160 a b) := tc_col a b (p1052 a b) (p37 a b) (p414 a b)
theorem p1054 : (c160 a b) = (c15 a b) := tc_sym (p1053 a b)
theorem p1055 : (c30 a b) = (c158 a b) := tc_sym (p1051 a b)
theorem p1056 : (c66 a b) = (c46 a b) := tc_col a b (p1055 a b) (p164 a b) (p411 a b)
theorem p1057 : (c46 a b) = (c66 a b) := tc_sym (p1056 a b)
theorem p1058 : (c66 a b) = (c46 a b) := tc_sym (p1057 a b)
theorem p1059 : (c30 a b) = (c158 a b) := tc_sym (p1051 a b)
theorem p1060 : (c29 a b) = (c242 a b) := tc_col a b (p1059 a b) (p69 a b) (p621 a b)
theorem p1061 : (c242 a b) = (c29 a b) := tc_sym (p1060 a b)
theorem p1062 : (c15 a b) = (c160 a b) := tc_sym (p1054 a b)
theorem p1063 : (c136 a b) = (c161 a b) := tc_col a b (p1062 a b) (p337 a b) (p416 a b)
theorem p1064 : (c161 a b) = (c136 a b) := tc_sym (p1063 a b)
theorem p1065 : (c46 a b) = (c66 a b) := tc_sym (p1058 a b)
theorem p1066 : (c46 a b) * TCGen.eval a b TCGen.a = (c30 a b) := tc_cong a b (p1065 a b) (p163 a b) rfl
theorem p1067 : (c30 a b) * TCGen.eval a b TCGen.A = (c46 a b) := tc_inv a b (p1066 a b)
theorem p1068 : (c46 a b) = (c66 a b) := tc_sym (p1058 a b)
theorem p1069 : (c269 a b) = (c65 a b) := tc_col a b (p1068 a b) (p702 a b) (p162 a b)
theorem p1070 : (c65 a b) = (c269 a b) := tc_sym (p1069 a b)
theorem p1071 : (c269 a b) = (c65 a b) := tc_sym (p1070 a b)
theorem p1072 : (c29 a b) = (c242 a b) := tc_sym (p1061 a b)
theorem p1073 : (c29 a b) * TCGen.eval a b TCGen.a = (c243 a b) := tc_cong a b (p1072 a b) (p623 a b) rfl
theorem p1074 : (c243 a b) * TCGen.eval a b TCGen.A = (c29 a b) := tc_inv a b (p1073 a b)
theorem p1075 : (c136 a b) = (c161 a b) := tc_sym (p1064 a b)
theorem p1076 : (c136 a b) * TCGen.eval a b TCGen.a = (c162 a b) := tc_cong a b (p1075 a b) (p418 a b) rfl
theorem p1077 : (c162 a b) * TCGen.eval a b TCGen.A = (c136 a b) := tc_inv a b (p1076 a b)
theorem p1078 : (c65 a b) = (c269 a b) := tc_sym (p1071 a b)
theorem p1079 : (c65 a b) * TCGen.eval a b TCGen.a = (c271 a b) := tc_cong a b (p1078 a b) (p706 a b) rfl
theorem p1080 : (c271 a b) * TCGen.eval a b TCGen.A = (c65 a b) := tc_inv a b (p1079 a b)
theorem p1084 : (c65 a b) = (c269 a b) := tc_sym (p1071 a b)
theorem p1085 : (c65 a b) * TCGen.eval a b TCGen.b = (c403 a b) := tc_cong a b (p1084 a b) (p1039 a b) rfl
theorem p1086 : (c403 a b) * TCGen.eval a b TCGen.B = (c65 a b) := tc_inv a b (p1085 a b)
theorem p1087 : (c65 a b) = (c269 a b) := tc_sym (p1071 a b)
theorem p1088 : (c65 a b) * TCGen.eval a b TCGen.B = (c46 a b) := tc_cong a b (p1087 a b) (p703 a b) rfl
theorem p1089 : (c46 a b) * TCGen.eval a b TCGen.b = (c65 a b) := tc_inv a b (p1088 a b)
theorem p1090 : (c368 a b) * TCGen.eval a b TCGen.B = (c405 a b) := rfl
theorem p1091 : (c405 a b) * TCGen.eval a b TCGen.b = (c368 a b) := tc_inv a b (p1090 a b)
theorem p1092 : (c405 a b) * TCGen.eval a b TCGen.a = (c45 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p310 a b)) (p956 a b)) (p1090 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p10 a b)) (p105 a b)) (p115 a b)) rfl
theorem p1093 : (c45 a b) * TCGen.eval a b TCGen.A = (c405 a b) := tc_inv a b (p1092 a b)
theorem p1094 : (c30 a b) * TCGen.eval a b TCGen.B = (c406 a b) := rfl
theorem p1095 : (c406 a b) * TCGen.eval a b TCGen.b = (c30 a b) := tc_inv a b (p1094 a b)
theorem p1096 : (c406 a b) * TCGen.eval a b TCGen.a = (c407 a b) := rfl
theorem p1097 : (c407 a b) * TCGen.eval a b TCGen.A = (c406 a b) := tc_inv a b (p1096 a b)
theorem p1098 : (c407 a b) * TCGen.eval a b TCGen.a = (c408 a b) := rfl
theorem p1099 : (c408 a b) * TCGen.eval a b TCGen.A = (c407 a b) := tc_inv a b (p1098 a b)
theorem p1100 : (c408 a b) * TCGen.eval a b TCGen.B = (c409 a b) := rfl
theorem p1101 : (c409 a b) * TCGen.eval a b TCGen.b = (c408 a b) := tc_inv a b (p1100 a b)
theorem p1102 : (c409 a b) * TCGen.eval a b TCGen.a = (c410 a b) := rfl
theorem p1103 : (c410 a b) * TCGen.eval a b TCGen.A = (c409 a b) := tc_inv a b (p1102 a b)
theorem p1104 : (c410 a b) * TCGen.eval a b TCGen.a = (c95 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p1066 a b)) (p1094 a b)) (p1096 a b)) (p1098 a b)) (p1100 a b)) (p1102 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p10 a b)) (p105 a b)) (p206 a b)) (p246 a b)) rfl
theorem p1105 : (c95 a b) * TCGen.eval a b TCGen.A = (c410 a b) := tc_inv a b (p1104 a b)
theorem p1106 : (c403 a b) * TCGen.eval a b TCGen.A = (c411 a b) := rfl
theorem p1107 : (c411 a b) * TCGen.eval a b TCGen.a = (c403 a b) := tc_inv a b (p1106 a b)
theorem p1108 : (c411 a b) * TCGen.eval a b TCGen.a = (c395 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p1089 a b)) (p160 a b)) (p159 a b)) (p1085 a b)) (p1106 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p310 a b)) (p308 a b)) (p307 a b)) (p1018 a b)) rfl
theorem p1109 : (c403 a b) = (c395 a b) := tc_col a b rfl (p1107 a b) (p1108 a b)
theorem p1110 : (c395 a b) = (c403 a b) := tc_sym (p1109 a b)
theorem p1111 : (c403 a b) = (c395 a b) := tc_sym (p1110 a b)
theorem p1112 : (c395 a b) = (c403 a b) := tc_sym (p1111 a b)
theorem p1113 : (c395 a b) * TCGen.eval a b TCGen.A = (c411 a b) := tc_cong a b (p1112 a b) (p1106 a b) rfl
theorem p1114 : (c411 a b) * TCGen.eval a b TCGen.a = (c395 a b) := tc_inv a b (p1113 a b)
theorem p1115 : (c395 a b) = (c403 a b) := tc_sym (p1111 a b)
theorem p1116 : (c396 a b) = (c65 a b) := tc_col a b (p1115 a b) (p1020 a b) (p1086 a b)
theorem p1117 : (c65 a b) = (c396 a b) := tc_sym (p1116 a b)
theorem p1118 : (c396 a b) = (c65 a b) := tc_sym (p1117 a b)
theorem p1119 : (c65 a b) = (c396 a b) := tc_sym (p1118 a b)
theorem p1120 : (c271 a b) = (c397 a b) := tc_col a b (p1119 a b) (p1079 a b) (p1022 a b)
theorem p1121 : (c397 a b) = (c271 a b) := tc_sym (p1120 a b)
theorem p1122 : (c65 a b) = (c396 a b) := tc_sym (p1118 a b)
theorem p1123 : (c65 a b) * TCGen.eval a b TCGen.b = (c395 a b) := tc_cong a b (p1122 a b) (p1021 a b) rfl
theorem p1124 : (c395 a b) * TCGen.eval a b TCGen.B = (c65 a b) := tc_inv a b (p1123 a b)
theorem p1125 : (c271 a b) = (c397 a b) := tc_sym (p1121 a b)
theorem p1126 : (c402 a b) = (c398 a b) := tc_col a b (p1125 a b) (p1036 a b) (p1024 a b)
theorem p1127 : (c398 a b) = (c402 a b) := tc_sym (p1126 a b)
theorem p1128 : (c402 a b) = (c398 a b) := tc_sym (p1127 a b)
theorem p1129 : (c398 a b) = (c402 a b) := tc_sym (p1128 a b)
theorem p1130 : (c398 a b) * TCGen.eval a b TCGen.b = (c271 a b) := tc_cong a b (p1129 a b) (p1037 a b) rfl
theorem p1131 : (c271 a b) * TCGen.eval a b TCGen.B = (c398 a b) := tc_inv a b (p1130 a b)
theorem p1132 : (c395 a b) * TCGen.eval a b TCGen.a = (c412 a b) := rfl
theorem p1133 : (c412 a b) * TCGen.eval a b TCGen.A = (c395 a b) := tc_inv a b (p1132 a b)
theorem p1134 : (c412 a b) * TCGen.eval a b TCGen.b = (c413 a b) := rfl
theorem p1135 : (c413 a b) * TCGen.eval a b TCGen.B = (c412 a b) := tc_inv a b (p1134 a b)
theorem p1136 : (c413 a b) * TCGen.eval a b TCGen.b = (c414 a b) := rfl
theorem p1137 : (c414 a b) * TCGen.eval a b TCGen.B = (c413 a b) := tc_inv a b (p1136 a b)
theorem p1138 : (c414 a b) * TCGen.eval a b TCGen.a = (c140 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p1089 a b)) (p1123 a b)) (p1132 a b)) (p1134 a b)) (p1136 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p9 a b)) (p15 a b)) (p27 a b)) (p25 a b)) (p348 a b)) rfl
theorem p1139 : (c140 a b) * TCGen.eval a b TCGen.A = (c414 a b) := tc_inv a b (p1138 a b)
theorem p1140 : (c412 a b) * TCGen.eval a b TCGen.B = (c415 a b) := rfl
theorem p1141 : (c415 a b) * TCGen.eval a b TCGen.b = (c412 a b) := tc_inv a b (p1140 a b)
theorem p1142 : (c415 a b) * TCGen.eval a b TCGen.B = (c416 a b) := rfl
theorem p1143 : (c416 a b) * TCGen.eval a b TCGen.b = (c415 a b) := tc_inv a b (p1142 a b)
theorem p1144 : (c416 a b) * TCGen.eval a b TCGen.a = (c133 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p310 a b)) (p1018 a b)) (p1132 a b)) (p1140 a b)) (p1142 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p10 a b)) (p12 a b)) (p27 a b)) (p334 a b)) (p332 a b)) rfl
theorem p1145 : (c133 a b) * TCGen.eval a b TCGen.A = (c416 a b) := tc_inv a b (p1144 a b)
theorem p1146 : (c382 a b) * TCGen.eval a b TCGen.a = (c417 a b) := rfl
theorem p1147 : (c417 a b) * TCGen.eval a b TCGen.A = (c382 a b) := tc_inv a b (p1146 a b)
theorem p1148 : (c417 a b) * TCGen.eval a b TCGen.a = (c418 a b) := rfl
theorem p1149 : (c418 a b) * TCGen.eval a b TCGen.A = (c417 a b) := tc_inv a b (p1148 a b)
theorem p1150 : (c418 a b) * TCGen.eval a b TCGen.B = (c419 a b) := rfl
theorem p1152 : (c419 a b) * TCGen.eval a b TCGen.a = (c420 a b) := rfl
theorem p1153 : (c420 a b) * TCGen.eval a b TCGen.A = (c419 a b) := tc_inv a b (p1152 a b)
theorem p1154 : (c420 a b) * TCGen.eval a b TCGen.a = (c421 a b) := rfl
theorem p1155 : (c421 a b) * TCGen.eval a b TCGen.A = (c420 a b) := tc_inv a b (p1154 a b)
theorem p1156 : (c421 a b) * TCGen.eval a b TCGen.a = (c422 a b) := rfl
theorem p1157 : (c422 a b) * TCGen.eval a b TCGen.A = (c421 a b) := tc_inv a b (p1156 a b)
theorem p1158 : (c422 a b) * TCGen.eval a b TCGen.B = (c423 a b) := rfl
theorem p1159 : (c423 a b) * TCGen.eval a b TCGen.b = (c422 a b) := tc_inv a b (p1158 a b)
theorem p1160 : (c423 a b) * TCGen.eval a b TCGen.a = (c81 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p1066 a b)) (p70 a b)) (p268 a b)) (p988 a b)) (p1146 a b)) (p1148 a b)) (p1150 a b)) (p1152 a b)) (p1154 a b)) (p1156 a b)) (p1158 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p10 a b)) (p105 a b)) (p206 a b)) rfl
theorem p1161 : (c81 a b) * TCGen.eval a b TCGen.A = (c423 a b) := tc_inv a b (p1160 a b)
theorem p1162 : (c243 a b) * TCGen.eval a b TCGen.b = (c424 a b) := rfl
theorem p1163 : (c424 a b) * TCGen.eval a b TCGen.B = (c243 a b) := tc_inv a b (p1162 a b)
theorem p1164 : (c424 a b) * TCGen.eval a b TCGen.A = (c425 a b) := rfl
theorem p1165 : (c425 a b) * TCGen.eval a b TCGen.a = (c424 a b) := tc_inv a b (p1164 a b)
theorem p1166 : (c424 a b) * TCGen.eval a b TCGen.a = (c426 a b) := rfl
theorem p1167 : (c426 a b) * TCGen.eval a b TCGen.A = (c424 a b) := tc_inv a b (p1166 a b)
theorem p1168 : (c426 a b) * TCGen.eval a b TCGen.b = (c427 a b) := rfl
theorem p1169 : (c427 a b) * TCGen.eval a b TCGen.B = (c426 a b) := tc_inv a b (p1168 a b)
theorem p1170 : (c427 a b) * TCGen.eval a b TCGen.A = (c428 a b) := rfl
theorem p1171 : (c428 a b) * TCGen.eval a b TCGen.a = (c427 a b) := tc_inv a b (p1170 a b)
theorem p1172 : (c428 a b) * TCGen.eval a b TCGen.a = (c123 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p1066 a b)) (p69 a b)) (p67 a b)) (p66 a b)) (p1073 a b)) (p1162 a b)) (p1164 a b)) (p1165 a b)) (p1166 a b)) (p1168 a b)) (p1170 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p310 a b)) (p308 a b)) rfl
theorem p1173 : (c427 a b) = (c123 a b) := tc_col a b rfl (p1171 a b) (p1172 a b)
theorem p1174 : (c123 a b) = (c427 a b) := tc_sym (p1173 a b)
theorem p1175 : (c427 a b) = (c123 a b) := tc_sym (p1174 a b)
theorem p1176 : (c123 a b) = (c427 a b) := tc_sym (p1175 a b)
theorem p1177 : (c123 a b) * TCGen.eval a b TCGen.A = (c428 a b) := tc_cong a b (p1176 a b) (p1170 a b) rfl
theorem p1178 : (c428 a b) * TCGen.eval a b TCGen.a = (c123 a b) := tc_inv a b (p1177 a b)
theorem p1179 : (c123 a b) = (c427 a b) := tc_sym (p1175 a b)
theorem p1180 : (c123 a b) * TCGen.eval a b TCGen.B = (c426 a b) := tc_cong a b (p1179 a b) (p1169 a b) rfl
theorem p1181 : (c426 a b) * TCGen.eval a b TCGen.b = (c123 a b) := tc_inv a b (p1180 a b)
theorem p1182 : (c29 a b) * TCGen.eval a b TCGen.b = (c429 a b) := rfl
theorem p1183 : (c429 a b) * TCGen.eval a b TCGen.B = (c29 a b) := tc_inv a b (p1182 a b)
theorem p1184 : (c429 a b) * TCGen.eval a b TCGen.a = (c430 a b) := rfl
theorem p1185 : (c430 a b) * TCGen.eval a b TCGen.A = (c429 a b) := tc_inv a b (p1184 a b)
theorem p1186 : (c430 a b) * TCGen.eval a b TCGen.a = (c431 a b) := rfl
theorem p1187 : (c431 a b) * TCGen.eval a b TCGen.A = (c430 a b) := tc_inv a b (p1186 a b)
theorem p1188 : (c431 a b) * TCGen.eval a b TCGen.b = (c432 a b) := rfl
theorem p1189 : (c432 a b) * TCGen.eval a b TCGen.B = (c431 a b) := tc_inv a b (p1188 a b)
theorem p1190 : (c432 a b) * TCGen.eval a b TCGen.b = (c433 a b) := rfl
theorem p1191 : (c433 a b) * TCGen.eval a b TCGen.B = (c432 a b) := tc_inv a b (p1190 a b)
theorem p1192 : (c433 a b) * TCGen.eval a b TCGen.a = (c434 a b) := rfl
theorem p1193 : (c434 a b) * TCGen.eval a b TCGen.A = (c433 a b) := tc_inv a b (p1192 a b)
theorem p1194 : (c434 a b) * TCGen.eval a b TCGen.a = (c435 a b) := rfl
theorem p1195 : (c435 a b) * TCGen.eval a b TCGen.A = (c434 a b) := tc_inv a b (p1194 a b)
theorem p1196 : (c435 a b) * TCGen.eval a b TCGen.b = (c22 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p1066 a b)) (p69 a b)) (p1182 a b)) (p1184 a b)) (p1186 a b)) (p1188 a b)) (p1190 a b)) (p1192 a b)) (p1194 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p9 a b)) (p15 a b)) (p27 a b)) (p55 a b)) (p53 a b)) rfl
theorem p1197 : (c22 a b) * TCGen.eval a b TCGen.B = (c435 a b) := tc_inv a b (p1196 a b)
theorem p1198 : (c406 a b) * TCGen.eval a b TCGen.A = (c436 a b) := rfl
theorem p1199 : (c436 a b) * TCGen.eval a b TCGen.a = (c406 a b) := tc_inv a b (p1198 a b)
theorem p1200 : (c407 a b) * TCGen.eval a b TCGen.B = (c437 a b) := rfl
theorem p1201 : (c437 a b) * TCGen.eval a b TCGen.b = (c407 a b) := tc_inv a b (p1200 a b)
theorem p1202 : (c437 a b) * TCGen.eval a b TCGen.A = (c438 a b) := rfl
theorem p1203 : (c438 a b) * TCGen.eval a b TCGen.a = (c437 a b) := tc_inv a b (p1202 a b)
theorem p1204 : (c437 a b) * TCGen.eval a b TCGen.a = (c439 a b) := rfl
theorem p1205 : (c439 a b) * TCGen.eval a b TCGen.A = (c437 a b) := tc_inv a b (p1204 a b)
theorem p1206 : (c439 a b) * TCGen.eval a b TCGen.B = (c64 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p1066 a b)) (p1094 a b)) (p1198 a b)) (p1199 a b)) (p1096 a b)) (p1200 a b)) (p1202 a b)) (p1203 a b)) (p1204 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p1089 a b)) (p160 a b)) (p158 a b)) (p157 a b)) rfl
theorem p1207 : (c64 a b) * TCGen.eval a b TCGen.b = (c439 a b) := tc_inv a b (p1206 a b)
theorem p1208 : (c406 a b) * TCGen.eval a b TCGen.B = (c440 a b) := rfl
theorem p1209 : (c440 a b) * TCGen.eval a b TCGen.b = (c406 a b) := tc_inv a b (p1208 a b)
theorem p1210 : (c440 a b) * TCGen.eval a b TCGen.a = (c441 a b) := rfl
theorem p1212 : (c441 a b) * TCGen.eval a b TCGen.a = (c442 a b) := rfl
theorem p1214 : (c442 a b) * TCGen.eval a b TCGen.B = (c443 a b) := rfl
theorem p1216 : (c443 a b) * TCGen.eval a b TCGen.B = (c444 a b) := rfl
theorem p1217 : (c444 a b) * TCGen.eval a b TCGen.b = (c443 a b) := tc_inv a b (p1216 a b)
theorem p1218 : (c444 a b) * TCGen.eval a b TCGen.a = (c445 a b) := rfl
theorem p1219 : (c445 a b) * TCGen.eval a b TCGen.A = (c444 a b) := tc_inv a b (p1218 a b)
theorem p1220 : (c445 a b) * TCGen.eval a b TCGen.a = (c446 a b) := rfl
theorem p1221 : (c446 a b) * TCGen.eval a b TCGen.A = (c445 a b) := tc_inv a b (p1220 a b)
theorem p1222 : (c446 a b) * TCGen.eval a b TCGen.B = (c447 a b) := rfl
theorem p1223 : (c447 a b) * TCGen.eval a b TCGen.b = (c446 a b) := tc_inv a b (p1222 a b)
theorem p1224 : (c447 a b) * TCGen.eval a b TCGen.B = (c23 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p1066 a b)) (p1094 a b)) (p1208 a b)) (p1210 a b)) (p1212 a b)) (p1214 a b)) (p1216 a b)) (p1218 a b)) (p1220 a b)) (p1222 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p10 a b)) (p12 a b)) (p27 a b)) (p55 a b)) rfl
theorem p1225 : (c23 a b) * TCGen.eval a b TCGen.b = (c447 a b) := tc_inv a b (p1224 a b)
theorem p1226 : (c398 a b) * TCGen.eval a b TCGen.a = (c448 a b) := rfl
theorem p1227 : (c448 a b) * TCGen.eval a b TCGen.A = (c398 a b) := tc_inv a b (p1226 a b)
theorem p1228 : (c448 a b) * TCGen.eval a b TCGen.b = (c449 a b) := rfl
theorem p1229 : (c449 a b) * TCGen.eval a b TCGen.B = (c448 a b) := tc_inv a b (p1228 a b)
theorem p1230 : (c449 a b) * TCGen.eval a b TCGen.a = (c450 a b) := rfl
theorem p1231 : (c450 a b) * TCGen.eval a b TCGen.A = (c449 a b) := tc_inv a b (p1230 a b)
theorem p1232 : (c450 a b) * TCGen.eval a b TCGen.B = (c451 a b) := rfl
theorem p1233 : (c451 a b) * TCGen.eval a b TCGen.b = (c450 a b) := tc_inv a b (p1232 a b)
theorem p1234 : (c451 a b) * TCGen.eval a b TCGen.a = (c452 a b) := rfl
theorem p1235 : (c452 a b) * TCGen.eval a b TCGen.A = (c451 a b) := tc_inv a b (p1234 a b)
theorem p1236 : (c452 a b) * TCGen.eval a b TCGen.b = (c453 a b) := rfl
theorem p1237 : (c453 a b) * TCGen.eval a b TCGen.B = (c452 a b) := tc_inv a b (p1236 a b)
theorem p1238 : (c453 a b) * TCGen.eval a b TCGen.a = (c454 a b) := rfl
theorem p1239 : (c454 a b) * TCGen.eval a b TCGen.A = (c453 a b) := tc_inv a b (p1238 a b)
theorem p1240 : (c454 a b) * TCGen.eval a b TCGen.B = (c455 a b) := rfl
theorem p1241 : (c455 a b) * TCGen.eval a b TCGen.b = (c454 a b) := tc_inv a b (p1240 a b)
theorem p1242 : (c455 a b) * TCGen.eval a b TCGen.a = (c40 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p1089 a b)) (p1079 a b)) (p1131 a b)) (p1226 a b)) (p1228 a b)) (p1230 a b)) (p1232 a b)) (p1234 a b)) (p1236 a b)) (p1238 a b)) (p1240 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p10 a b)) (p105 a b)) (p103 a b)) rfl
theorem p1243 : (c40 a b) * TCGen.eval a b TCGen.A = (c455 a b) := tc_inv a b (p1242 a b)
theorem p1244 : (c439 a b) * TCGen.eval a b TCGen.a = (c456 a b) := rfl
theorem p1245 : (c456 a b) * TCGen.eval a b TCGen.A = (c439 a b) := tc_inv a b (p1244 a b)
theorem p1246 : (c456 a b) * TCGen.eval a b TCGen.b = (c457 a b) := rfl
theorem p1247 : (c457 a b) * TCGen.eval a b TCGen.B = (c456 a b) := tc_inv a b (p1246 a b)
theorem p1248 : (c457 a b) * TCGen.eval a b TCGen.A = (c458 a b) := rfl
theorem p1249 : (c458 a b) * TCGen.eval a b TCGen.a = (c457 a b) := tc_inv a b (p1248 a b)
theorem p1250 : (c458 a b) * TCGen.eval a b TCGen.b = (c459 a b) := rfl
theorem p1251 : (c459 a b) * TCGen.eval a b TCGen.B = (c458 a b) := tc_inv a b (p1250 a b)
theorem p1252 : (c459 a b) * TCGen.eval a b TCGen.a = (c460 a b) := rfl
theorem p1253 : (c460 a b) * TCGen.eval a b TCGen.A = (c459 a b) := tc_inv a b (p1252 a b)
theorem p1254 : (c460 a b) * TCGen.eval a b TCGen.b = (c237 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p1089 a b)) (p160 a b)) (p1207 a b)) (p1244 a b)) (p1246 a b)) (p1248 a b)) (p1250 a b)) (p1252 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p9 a b)) (p0 a b)) (p28 a b)) (p87 a b)) (p185 a b)) (p606 a b)) rfl
theorem p1255 : (c237 a b) * TCGen.eval a b TCGen.B = (c460 a b) := tc_inv a b (p1254 a b)
theorem p1256 : (c64 a b) * TCGen.eval a b TCGen.B = (c461 a b) := rfl
theorem p1257 : (c461 a b) * TCGen.eval a b TCGen.b = (c64 a b) := tc_inv a b (p1256 a b)
theorem p1258 : (c461 a b) * TCGen.eval a b TCGen.a = (c462 a b) := rfl
theorem p1259 : (c462 a b) * TCGen.eval a b TCGen.A = (c461 a b) := tc_inv a b (p1258 a b)
theorem p1260 : (c462 a b) * TCGen.eval a b TCGen.b = (c463 a b) := rfl
theorem p1261 : (c463 a b) * TCGen.eval a b TCGen.B = (c462 a b) := tc_inv a b (p1260 a b)
theorem p1262 : (c463 a b) * TCGen.eval a b TCGen.A = (c464 a b) := rfl
theorem p1263 : (c464 a b) * TCGen.eval a b TCGen.a = (c463 a b) := tc_inv a b (p1262 a b)
theorem p1264 : (c464 a b) * TCGen.eval a b TCGen.B = (c465 a b) := rfl
theorem p1265 : (c465 a b) * TCGen.eval a b TCGen.b = (c464 a b) := tc_inv a b (p1264 a b)
theorem p1266 : (c465 a b) * TCGen.eval a b TCGen.a = (c466 a b) := rfl
theorem p1267 : (c466 a b) * TCGen.eval a b TCGen.A = (c465 a b) := tc_inv a b (p1266 a b)
theorem p1268 : (c466 a b) * TCGen.eval a b TCGen.b = (c467 a b) := rfl
theorem p1269 : (c467 a b) * TCGen.eval a b TCGen.B = (c466 a b) := tc_inv a b (p1268 a b)
theorem p1270 : (c467 a b) * TCGen.eval a b TCGen.A = (c468 a b) := rfl
theorem p1271 : (c468 a b) * TCGen.eval a b TCGen.a = (c467 a b) := tc_inv a b (p1270 a b)
theorem p1272 : (c468 a b) * TCGen.eval a b TCGen.B = (c469 a b) := rfl
theorem p1273 : (c469 a b) * TCGen.eval a b TCGen.b = (c468 a b) := tc_inv a b (p1272 a b)
theorem p1274 : (c469 a b) * TCGen.eval a b TCGen.a = (c339 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p1089 a b)) (p160 a b)) (p1256 a b)) (p1258 a b)) (p1260 a b)) (p1262 a b)) (p1264 a b)) (p1266 a b)) (p1268 a b)) (p1270 a b)) (p1272 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p10 a b)) (p118 a b)) (p887 a b)) rfl
theorem p1275 : (c339 a b) * TCGen.eval a b TCGen.A = (c469 a b) := tc_inv a b (p1274 a b)
theorem p1276 : (c369 a b) * TCGen.eval a b TCGen.b = (c470 a b) := rfl
theorem p1277 : (c470 a b) * TCGen.eval a b TCGen.B = (c369 a b) := tc_inv a b (p1276 a b)
theorem p1278 : (c470 a b) * TCGen.eval a b TCGen.b = (c471 a b) := rfl
theorem p1279 : (c471 a b) * TCGen.eval a b TCGen.B = (c470 a b) := tc_inv a b (p1278 a b)
theorem p1280 : (c471 a b) * TCGen.eval a b TCGen.a = (c472 a b) := rfl
theorem p1281 : (c472 a b) * TCGen.eval a b TCGen.A = (c471 a b) := tc_inv a b (p1280 a b)
theorem p1282 : (c472 a b) * TCGen.eval a b TCGen.b = (c39 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p116 a b)) (p1089 a b)) (p1123 a b)) (p1019 a b)) (p956 a b)) (p958 a b)) (p1276 a b)) (p1278 a b)) (p1280 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4 a b)) (p9 a b)) (p15 a b)) (p13 a b)) (p105 a b)) (p103 a b)) (p101 a b)) rfl
theorem p1283 : (c39 a b) * TCGen.eval a b TCGen.B = (c472 a b) := tc_inv a b (p1282 a b)
theorem p1284 : (c368 a b) * TCGen.eval a b TCGen.a = (c473 a b) := rfl
theorem p1285 : (c473 a b) * TCGen.eval a b TCGen.A = (c368 a b) := tc_inv a b (p1284 a b)
theorem p1286 : (c45 a b) * TCGen.eval a b TCGen.a = (c474 a b) := rfl
theorem p1287 : (c474 a b) * TCGen.eval a b TCGen.A = (c45 a b) := tc_inv a b (p1286 a b)
theorem p1289 : (c405 a b) * TCGen.eval a b TCGen.B = (c475 a b) := rfl
theorem p1290 : (c475 a b) * TCGen.eval a b TCGen.b = (c405 a b) := tc_inv a b (p1289 a b)
theorem p1292 : (c274 a b) * TCGen.eval a b TCGen.a = (c41 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p722 a b)) (path_step a b (path_nil a b (c5 a b)) (p105 a b)) rfl
theorem p1293 : (c274 a b) = (c81 a b) := tc_col_i a b (p1292 a b) (p206 a b) rfl
theorem p1294 : (c81 a b) = (c274 a b) := tc_sym (p1293 a b)
theorem p1295 : (c274 a b) = (c81 a b) := tc_sym (p1294 a b)
theorem p1296 : (c81 a b) = (c274 a b) := tc_sym (p1295 a b)
theorem p1297 : (c423 a b) = (c47 a b) := tc_col a b (p1296 a b) (p1161 a b) (p723 a b)
theorem p1298 : (c47 a b) = (c423 a b) := tc_sym (p1297 a b)
theorem p1299 : (c423 a b) = (c47 a b) := tc_sym (p1298 a b)
theorem p1300 : (c81 a b) = (c274 a b) := tc_sym (p1295 a b)
theorem p1301 : (c95 a b) = (c275 a b) := tc_col a b (p1300 a b) (p246 a b) (p724 a b)
theorem p1302 : (c275 a b) = (c95 a b) := tc_sym (p1301 a b)
theorem p1303 : (c81 a b) = (c274 a b) := tc_sym (p1295 a b)
theorem p1304 : (c80 a b) = (c284 a b) := tc_col a b (p1303 a b) (p204 a b) (p754 a b)
theorem p1305 : (c284 a b) = (c80 a b) := tc_sym (p1304 a b)
theorem p1306 : (c47 a b) = (c423 a b) := tc_sym (p1299 a b)
theorem p1307 : (c47 a b) * TCGen.eval a b TCGen.a = (c81 a b) := tc_cong a b (p1306 a b) (p1160 a b) rfl
theorem p1308 : (c81 a b) * TCGen.eval a b TCGen.A = (c47 a b) := tc_inv a b (p1307 a b)
theorem p1309 : (c47 a b) = (c423 a b) := tc_sym (p1299 a b)
theorem p1310 : (c335 a b) = (c422 a b) := tc_col a b (p1309 a b) (p877 a b) (p1159 a b)
theorem p1311 : (c422 a b) = (c335 a b) := tc_sym (p1310 a b)
theorem p1312 : (c95 a b) = (c275 a b) := tc_sym (p1302 a b)
theorem p1313 : (c94 a b) = (c276 a b) := tc_col a b (p1312 a b) (p244 a b) (p726 a b)
theorem p1314 : (c276 a b) = (c94 a b) := tc_sym (p1313 a b)
theorem p1315 : (c80 a b) = (c284 a b) := tc_sym (p1305 a b)
theorem p1316 : (c79 a b) = (c285 a b) := tc_col a b (p1315 a b) (p202 a b) (p756 a b)
theorem p1317 : (c285 a b) = (c79 a b) := tc_sym (p1316 a b)
theorem p1318 : (c335 a b) = (c422 a b) := tc_sym (p1311 a b)
theorem p1319 : (c335 a b) * TCGen.eval a b TCGen.A = (c421 a b) := tc_cong a b (p1318 a b) (p1157 a b) rfl
theorem p1320 : (c421 a b) * TCGen.eval a b TCGen.a = (c335 a b) := tc_inv a b (p1319 a b)
theorem p1321 : (c94 a b) = (c276 a b) := tc_sym (p1314 a b)
theorem p1322 : (c94 a b) * TCGen.eval a b TCGen.a = (c277 a b) := tc_cong a b (p1321 a b) (p728 a b) rfl
theorem p1324 : (c79 a b) = (c285 a b) := tc_sym (p1317 a b)
theorem p1325 : (c79 a b) * TCGen.eval a b TCGen.a = (c286 a b) := tc_cong a b (p1324 a b) (p758 a b) rfl
theorem p1326 : (c286 a b) * TCGen.eval a b TCGen.A = (c79 a b) := tc_inv a b (p1325 a b)
theorem p1327 : (c335 a b) * TCGen.eval a b TCGen.a = (c476 a b) := rfl
theorem p1328 : (c476 a b) * TCGen.eval a b TCGen.A = (c335 a b) := tc_inv a b (p1327 a b)
theorem p1329 : (c476 a b) * TCGen.eval a b TCGen.b = (c104 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p877 a b)) (p1327 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p11 a b)) (p39 a b)) (p268 a b)) (p266 a b)) rfl
theorem p1330 : (c104 a b) * TCGen.eval a b TCGen.B = (c476 a b) := tc_inv a b (p1329 a b)
theorem p1331 : (c339 a b) * TCGen.eval a b TCGen.a = (c477 a b) := rfl
theorem p1332 : (c477 a b) * TCGen.eval a b TCGen.A = (c339 a b) := tc_inv a b (p1331 a b)
theorem p1333 : (c477 a b) * TCGen.eval a b TCGen.B = (c478 a b) := rfl
theorem p1334 : (c478 a b) * TCGen.eval a b TCGen.b = (c477 a b) := tc_inv a b (p1333 a b)
theorem p1335 : (c478 a b) * TCGen.eval a b TCGen.a = (c134 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p887 a b)) (p1331 a b)) (p1333 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p12 a b)) (p27 a b)) (p334 a b)) rfl
theorem p1336 : (c134 a b) * TCGen.eval a b TCGen.A = (c478 a b) := tc_inv a b (p1335 a b)
theorem p1337 : (c95 a b) * TCGen.eval a b TCGen.a = (c479 a b) := rfl
theorem p1338 : (c479 a b) * TCGen.eval a b TCGen.A = (c95 a b) := tc_inv a b (p1337 a b)
theorem p1339 : (c479 a b) * TCGen.eval a b TCGen.a = (c480 a b) := rfl
theorem p1340 : (c480 a b) * TCGen.eval a b TCGen.A = (c479 a b) := tc_inv a b (p1339 a b)
theorem p1341 : (c480 a b) * TCGen.eval a b TCGen.b = (c481 a b) := rfl
theorem p1342 : (c481 a b) * TCGen.eval a b TCGen.B = (c480 a b) := tc_inv a b (p1341 a b)
theorem p1343 : (c481 a b) * TCGen.eval a b TCGen.a = (c436 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p1307 a b)) (p246 a b)) (p1337 a b)) (p1339 a b)) (p1341 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p11 a b)) (p39 a b)) (p71 a b)) (p1094 a b)) (p1198 a b)) rfl
theorem p1344 : (c436 a b) * TCGen.eval a b TCGen.A = (c481 a b) := tc_inv a b (p1343 a b)
theorem p1345 : (c80 a b) * TCGen.eval a b TCGen.a = (c482 a b) := rfl
theorem p1346 : (c482 a b) * TCGen.eval a b TCGen.A = (c80 a b) := tc_inv a b (p1345 a b)
theorem p1347 : (c482 a b) * TCGen.eval a b TCGen.a = (c483 a b) := rfl
theorem p1348 : (c483 a b) * TCGen.eval a b TCGen.A = (c482 a b) := tc_inv a b (p1347 a b)
theorem p1349 : (c483 a b) * TCGen.eval a b TCGen.B = (c484 a b) := rfl
theorem p1350 : (c484 a b) * TCGen.eval a b TCGen.b = (c483 a b) := tc_inv a b (p1349 a b)
theorem p1351 : (c484 a b) * TCGen.eval a b TCGen.a = (c485 a b) := rfl
theorem p1352 : (c485 a b) * TCGen.eval a b TCGen.A = (c484 a b) := tc_inv a b (p1351 a b)
theorem p1353 : (c485 a b) * TCGen.eval a b TCGen.a = (c447 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p1307 a b)) (p204 a b)) (p1345 a b)) (p1347 a b)) (p1349 a b)) (p1351 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p12 a b)) (p27 a b)) (p55 a b)) (p1225 a b)) rfl
theorem p1354 : (c447 a b) * TCGen.eval a b TCGen.A = (c485 a b) := tc_inv a b (p1353 a b)
theorem p1355 : (c336 a b) * TCGen.eval a b TCGen.A = (c486 a b) := rfl
theorem p1356 : (c486 a b) * TCGen.eval a b TCGen.a = (c336 a b) := tc_inv a b (p1355 a b)
theorem p1357 : (c486 a b) * TCGen.eval a b TCGen.a = (c340 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p877 a b)) (p1319 a b)) (p1320 a b)) (p879 a b)) (p1355 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p887 a b)) (p1275 a b)) (p1274 a b)) (p889 a b)) rfl
theorem p1358 : (c336 a b) = (c340 a b) := tc_col a b rfl (p1356 a b) (p1357 a b)
theorem p1359 : (c340 a b) = (c336 a b) := tc_sym (p1358 a b)
theorem p1360 : (c336 a b) = (c340 a b) := tc_sym (p1359 a b)
theorem p1361 : (c337 a b) = (c341 a b) := tc_col a b (p1360 a b) (p881 a b) (p891 a b)
theorem p1362 : (c341 a b) = (c337 a b) := tc_sym (p1361 a b)
theorem p1363 : (c336 a b) = (c340 a b) := tc_sym (p1359 a b)
theorem p1364 : (c336 a b) * TCGen.eval a b TCGen.b = (c339 a b) := tc_cong a b (p1363 a b) (p890 a b) rfl
theorem p1365 : (c339 a b) * TCGen.eval a b TCGen.B = (c336 a b) := tc_inv a b (p1364 a b)
theorem p1366 : (c337 a b) = (c341 a b) := tc_sym (p1362 a b)
theorem p1367 : (c337 a b) * TCGen.eval a b TCGen.B = (c342 a b) := tc_cong a b (p1366 a b) (p893 a b) rfl
theorem p1368 : (c342 a b) * TCGen.eval a b TCGen.b = (c337 a b) := tc_inv a b (p1367 a b)
theorem p1369 : (c474 a b) * TCGen.eval a b TCGen.a = (c487 a b) := rfl
theorem p1370 : (c487 a b) * TCGen.eval a b TCGen.A = (c474 a b) := tc_inv a b (p1369 a b)
theorem p1371 : (c487 a b) * TCGen.eval a b TCGen.a = (c488 a b) := rfl
theorem p1372 : (c488 a b) * TCGen.eval a b TCGen.A = (c487 a b) := tc_inv a b (p1371 a b)
theorem p1373 : (c488 a b) * TCGen.eval a b TCGen.b = (c489 a b) := rfl
theorem p1374 : (c489 a b) * TCGen.eval a b TCGen.B = (c488 a b) := tc_inv a b (p1373 a b)
theorem p1375 : (c489 a b) * TCGen.eval a b TCGen.a = (c428 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p1307 a b)) (p205 a b)) (p115 a b)) (p1286 a b)) (p1369 a b)) (p1371 a b)) (p1373 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p11 a b)) (p39 a b)) (p71 a b)) (p1067 a b)) (p310 a b)) (p308 a b)) (p1177 a b)) rfl
theorem p1376 : (c428 a b) * TCGen.eval a b TCGen.A = (c489 a b) := tc_inv a b (p1375 a b)
theorem p1377 : (c40 a b) * TCGen.eval a b TCGen.a = (c490 a b) := rfl
theorem p1378 : (c490 a b) * TCGen.eval a b TCGen.A = (c40 a b) := tc_inv a b (p1377 a b)
theorem p1379 : (c490 a b) * TCGen.eval a b TCGen.a = (c491 a b) := rfl
theorem p1380 : (c491 a b) * TCGen.eval a b TCGen.A = (c490 a b) := tc_inv a b (p1379 a b)
theorem p1381 : (c491 a b) * TCGen.eval a b TCGen.a = (c492 a b) := rfl
theorem p1382 : (c492 a b) * TCGen.eval a b TCGen.A = (c491 a b) := tc_inv a b (p1381 a b)
theorem p1383 : (c492 a b) * TCGen.eval a b TCGen.B = (c493 a b) := rfl
theorem p1385 : (c493 a b) * TCGen.eval a b TCGen.a = (c494 a b) := rfl
theorem p1386 : (c494 a b) * TCGen.eval a b TCGen.A = (c493 a b) := tc_inv a b (p1385 a b)
theorem p1387 : (c494 a b) * TCGen.eval a b TCGen.a = (c495 a b) := rfl
theorem p1388 : (c495 a b) * TCGen.eval a b TCGen.A = (c494 a b) := tc_inv a b (p1387 a b)
theorem p1389 : (c495 a b) * TCGen.eval a b TCGen.a = (c496 a b) := rfl
theorem p1390 : (c496 a b) * TCGen.eval a b TCGen.A = (c495 a b) := tc_inv a b (p1389 a b)
theorem p1391 : (c496 a b) * TCGen.eval a b TCGen.B = (c58 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p1307 a b)) (p205 a b)) (p103 a b)) (p1377 a b)) (p1379 a b)) (p1381 a b)) (p1383 a b)) (p1385 a b)) (p1387 a b)) (p1389 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p12 a b)) (p27 a b)) (p55 a b)) (p146 a b)) rfl
theorem p1392 : (c58 a b) * TCGen.eval a b TCGen.b = (c496 a b) := tc_inv a b (p1391 a b)
theorem p1393 : (c479 a b) * TCGen.eval a b TCGen.b = (c497 a b) := rfl
theorem p1394 : (c497 a b) * TCGen.eval a b TCGen.B = (c479 a b) := tc_inv a b (p1393 a b)
theorem p1395 : (c497 a b) * TCGen.eval a b TCGen.A = (c498 a b) := rfl
theorem p1396 : (c498 a b) * TCGen.eval a b TCGen.a = (c497 a b) := tc_inv a b (p1395 a b)
theorem p1397 : (c497 a b) * TCGen.eval a b TCGen.a = (c499 a b) := rfl
theorem p1398 : (c499 a b) * TCGen.eval a b TCGen.A = (c497 a b) := tc_inv a b (p1397 a b)
theorem p1399 : (c499 a b) * TCGen.eval a b TCGen.b = (c500 a b) := rfl
theorem p1400 : (c500 a b) * TCGen.eval a b TCGen.B = (c499 a b) := tc_inv a b (p1399 a b)
theorem p1401 : (c500 a b) * TCGen.eval a b TCGen.A = (c501 a b) := rfl
theorem p1402 : (c501 a b) * TCGen.eval a b TCGen.a = (c500 a b) := tc_inv a b (p1401 a b)
theorem p1403 : (c501 a b) * TCGen.eval a b TCGen.a = (c469 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p1307 a b)) (p246 a b)) (p1105 a b)) (p1104 a b)) (p1337 a b)) (p1393 a b)) (p1395 a b)) (p1396 a b)) (p1397 a b)) (p1399 a b)) (p1401 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p887 a b)) (p1275 a b)) rfl
theorem p1404 : (c500 a b) = (c469 a b) := tc_col a b rfl (p1402 a b) (p1403 a b)
theorem p1405 : (c469 a b) = (c500 a b) := tc_sym (p1404 a b)
theorem p1406 : (c500 a b) = (c469 a b) := tc_sym (p1405 a b)
theorem p1407 : (c469 a b) = (c500 a b) := tc_sym (p1406 a b)
theorem p1408 : (c469 a b) * TCGen.eval a b TCGen.A = (c501 a b) := tc_cong a b (p1407 a b) (p1401 a b) rfl
theorem p1409 : (c501 a b) * TCGen.eval a b TCGen.a = (c469 a b) := tc_inv a b (p1408 a b)
theorem p1410 : (c469 a b) = (c500 a b) := tc_sym (p1406 a b)
theorem p1411 : (c469 a b) * TCGen.eval a b TCGen.B = (c499 a b) := tc_cong a b (p1410 a b) (p1400 a b) rfl
theorem p1412 : (c499 a b) * TCGen.eval a b TCGen.b = (c469 a b) := tc_inv a b (p1411 a b)
theorem p1413 : (c80 a b) * TCGen.eval a b TCGen.A = (c502 a b) := rfl
theorem p1414 : (c502 a b) * TCGen.eval a b TCGen.a = (c80 a b) := tc_inv a b (p1413 a b)
theorem p1415 : (c482 a b) * TCGen.eval a b TCGen.B = (c503 a b) := rfl
theorem p1416 : (c503 a b) * TCGen.eval a b TCGen.b = (c482 a b) := tc_inv a b (p1415 a b)
theorem p1417 : (c503 a b) * TCGen.eval a b TCGen.A = (c504 a b) := rfl
theorem p1418 : (c504 a b) * TCGen.eval a b TCGen.a = (c503 a b) := tc_inv a b (p1417 a b)
theorem p1419 : (c503 a b) * TCGen.eval a b TCGen.a = (c505 a b) := rfl
theorem p1420 : (c505 a b) * TCGen.eval a b TCGen.A = (c503 a b) := tc_inv a b (p1419 a b)
theorem p1421 : (c505 a b) * TCGen.eval a b TCGen.B = (c421 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p1307 a b)) (p204 a b)) (p1413 a b)) (p1414 a b)) (p1345 a b)) (p1415 a b)) (p1417 a b)) (p1418 a b)) (p1419 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p877 a b)) (p1319 a b)) (p1155 a b)) (p1154 a b)) rfl
theorem p1422 : (c421 a b) * TCGen.eval a b TCGen.b = (c505 a b) := tc_inv a b (p1421 a b)
theorem p1423 : (c476 a b) * TCGen.eval a b TCGen.B = (c506 a b) := rfl
theorem p1424 : (c506 a b) * TCGen.eval a b TCGen.b = (c476 a b) := tc_inv a b (p1423 a b)
theorem p1425 : (c506 a b) * TCGen.eval a b TCGen.a = (c507 a b) := rfl
theorem p1426 : (c507 a b) * TCGen.eval a b TCGen.A = (c506 a b) := tc_inv a b (p1425 a b)
theorem p1427 : (c507 a b) * TCGen.eval a b TCGen.b = (c508 a b) := rfl
theorem p1428 : (c508 a b) * TCGen.eval a b TCGen.B = (c507 a b) := tc_inv a b (p1427 a b)
theorem p1429 : (c508 a b) * TCGen.eval a b TCGen.a = (c509 a b) := rfl
theorem p1430 : (c509 a b) * TCGen.eval a b TCGen.A = (c508 a b) := tc_inv a b (p1429 a b)
theorem p1431 : (c509 a b) * TCGen.eval a b TCGen.B = (c510 a b) := rfl
theorem p1432 : (c510 a b) * TCGen.eval a b TCGen.b = (c509 a b) := tc_inv a b (p1431 a b)
theorem p1433 : (c510 a b) * TCGen.eval a b TCGen.a = (c511 a b) := rfl
theorem p1434 : (c511 a b) * TCGen.eval a b TCGen.A = (c510 a b) := tc_inv a b (p1433 a b)
theorem p1435 : (c511 a b) * TCGen.eval a b TCGen.b = (c512 a b) := rfl
theorem p1436 : (c512 a b) * TCGen.eval a b TCGen.B = (c511 a b) := tc_inv a b (p1435 a b)
theorem p1437 : (c512 a b) * TCGen.eval a b TCGen.a = (c141 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p877 a b)) (p1327 a b)) (p1423 a b)) (p1425 a b)) (p1427 a b)) (p1429 a b)) (p1431 a b)) (p1433 a b)) (p1435 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p12 a b)) (p27 a b)) (p25 a b)) (p23 a b)) (p351 a b)) rfl
theorem p1438 : (c141 a b) * TCGen.eval a b TCGen.A = (c512 a b) := tc_inv a b (p1437 a b)
theorem p1439 : (c505 a b) * TCGen.eval a b TCGen.a = (c513 a b) := rfl
theorem p1440 : (c513 a b) * TCGen.eval a b TCGen.A = (c505 a b) := tc_inv a b (p1439 a b)
theorem p1441 : (c513 a b) * TCGen.eval a b TCGen.b = (c514 a b) := rfl
theorem p1442 : (c514 a b) * TCGen.eval a b TCGen.B = (c513 a b) := tc_inv a b (p1441 a b)
theorem p1443 : (c514 a b) * TCGen.eval a b TCGen.A = (c515 a b) := rfl
theorem p1444 : (c515 a b) * TCGen.eval a b TCGen.a = (c514 a b) := tc_inv a b (p1443 a b)
theorem p1445 : (c515 a b) * TCGen.eval a b TCGen.b = (c516 a b) := rfl
theorem p1446 : (c516 a b) * TCGen.eval a b TCGen.B = (c515 a b) := tc_inv a b (p1445 a b)
theorem p1447 : (c516 a b) * TCGen.eval a b TCGen.a = (c517 a b) := rfl
theorem p1448 : (c517 a b) * TCGen.eval a b TCGen.A = (c516 a b) := tc_inv a b (p1447 a b)
theorem p1449 : (c517 a b) * TCGen.eval a b TCGen.b = (c518 a b) := rfl
theorem p1450 : (c518 a b) * TCGen.eval a b TCGen.B = (c517 a b) := tc_inv a b (p1449 a b)
theorem p1451 : (c518 a b) * TCGen.eval a b TCGen.A = (c426 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p877 a b)) (p1319 a b)) (p1422 a b)) (p1439 a b)) (p1441 a b)) (p1443 a b)) (p1445 a b)) (p1447 a b)) (p1449 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p11 a b)) (p116 a b)) (p310 a b)) (p308 a b)) (p1180 a b)) rfl
theorem p1452 : (c426 a b) * TCGen.eval a b TCGen.a = (c518 a b) := tc_inv a b (p1451 a b)
theorem p1453 : (c421 a b) * TCGen.eval a b TCGen.B = (c519 a b) := rfl
theorem p1454 : (c519 a b) * TCGen.eval a b TCGen.b = (c421 a b) := tc_inv a b (p1453 a b)
theorem p1455 : (c519 a b) * TCGen.eval a b TCGen.a = (c520 a b) := rfl
theorem p1456 : (c520 a b) * TCGen.eval a b TCGen.A = (c519 a b) := tc_inv a b (p1455 a b)
theorem p1457 : (c520 a b) * TCGen.eval a b TCGen.b = (c521 a b) := rfl
theorem p1458 : (c521 a b) * TCGen.eval a b TCGen.B = (c520 a b) := tc_inv a b (p1457 a b)
theorem p1459 : (c521 a b) * TCGen.eval a b TCGen.A = (c522 a b) := rfl
theorem p1460 : (c522 a b) * TCGen.eval a b TCGen.a = (c521 a b) := tc_inv a b (p1459 a b)
theorem p1461 : (c522 a b) * TCGen.eval a b TCGen.B = (c523 a b) := rfl
theorem p1462 : (c523 a b) * TCGen.eval a b TCGen.b = (c522 a b) := tc_inv a b (p1461 a b)
theorem p1463 : (c523 a b) * TCGen.eval a b TCGen.a = (c524 a b) := rfl
theorem p1464 : (c524 a b) * TCGen.eval a b TCGen.A = (c523 a b) := tc_inv a b (p1463 a b)
theorem p1465 : (c524 a b) * TCGen.eval a b TCGen.b = (c525 a b) := rfl
theorem p1466 : (c525 a b) * TCGen.eval a b TCGen.B = (c524 a b) := tc_inv a b (p1465 a b)
theorem p1467 : (c525 a b) * TCGen.eval a b TCGen.A = (c526 a b) := rfl
theorem p1468 : (c526 a b) * TCGen.eval a b TCGen.a = (c525 a b) := tc_inv a b (p1467 a b)
theorem p1469 : (c526 a b) * TCGen.eval a b TCGen.B = (c113 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p877 a b)) (p1319 a b)) (p1453 a b)) (p1455 a b)) (p1457 a b)) (p1459 a b)) (p1461 a b)) (p1463 a b)) (p1465 a b)) (p1467 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p12 a b)) (p120 a b)) (p288 a b)) (p286 a b)) rfl
theorem p1470 : (c113 a b) * TCGen.eval a b TCGen.b = (c526 a b) := tc_inv a b (p1469 a b)
theorem p1471 : (c477 a b) * TCGen.eval a b TCGen.b = (c527 a b) := rfl
theorem p1472 : (c527 a b) * TCGen.eval a b TCGen.B = (c477 a b) := tc_inv a b (p1471 a b)
theorem p1473 : (c527 a b) * TCGen.eval a b TCGen.b = (c528 a b) := rfl
theorem p1474 : (c528 a b) * TCGen.eval a b TCGen.B = (c527 a b) := tc_inv a b (p1473 a b)
theorem p1475 : (c528 a b) * TCGen.eval a b TCGen.b = (c529 a b) := rfl
theorem p1476 : (c529 a b) * TCGen.eval a b TCGen.B = (c528 a b) := tc_inv a b (p1475 a b)
theorem p1477 : (c529 a b) * TCGen.eval a b TCGen.a = (c530 a b) := rfl
theorem p1478 : (c530 a b) * TCGen.eval a b TCGen.A = (c529 a b) := tc_inv a b (p1477 a b)
theorem p1479 : (c530 a b) * TCGen.eval a b TCGen.b = (c140 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p877 a b)) (p879 a b)) (p1364 a b)) (p1331 a b)) (p1471 a b)) (p1473 a b)) (p1475 a b)) (p1477 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p11 a b)) (p9 a b)) (p15 a b)) (p27 a b)) (p25 a b)) (p348 a b)) rfl
theorem p1480 : (c140 a b) * TCGen.eval a b TCGen.B = (c530 a b) := tc_inv a b (p1479 a b)
theorem p1481 : (c506 a b) * TCGen.eval a b TCGen.B = (c531 a b) := rfl
theorem p1482 : (c531 a b) * TCGen.eval a b TCGen.b = (c506 a b) := tc_inv a b (p1481 a b)
theorem p1483 : (c531 a b) * TCGen.eval a b TCGen.B = (c532 a b) := rfl
theorem p1484 : (c532 a b) * TCGen.eval a b TCGen.b = (c531 a b) := tc_inv a b (p1483 a b)
theorem p1485 : (c532 a b) * TCGen.eval a b TCGen.a = (c533 a b) := rfl
theorem p1486 : (c533 a b) * TCGen.eval a b TCGen.A = (c532 a b) := tc_inv a b (p1485 a b)
theorem p1487 : (c533 a b) * TCGen.eval a b TCGen.B = (c142 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p118 a b)) (p887 a b)) (p1365 a b)) (p880 a b)) (p1327 a b)) (p1423 a b)) (p1481 a b)) (p1483 a b)) (p1485 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c5 a b)) (p12 a b)) (p14 a b)) (p8 a b)) (p39 a b)) (p37 a b)) (p354 a b)) rfl
theorem p1488 : (c142 a b) * TCGen.eval a b TCGen.b = (c533 a b) := tc_inv a b (p1487 a b)
theorem p1489 : (c477 a b) * TCGen.eval a b TCGen.a = (c534 a b) := rfl
theorem p1490 : (c534 a b) * TCGen.eval a b TCGen.A = (c477 a b) := tc_inv a b (p1489 a b)
theorem p1491 : (c134 a b) * TCGen.eval a b TCGen.a = (c535 a b) := rfl
theorem p1492 : (c535 a b) * TCGen.eval a b TCGen.A = (c134 a b) := tc_inv a b (p1491 a b)
theorem p1494 : (c476 a b) * TCGen.eval a b TCGen.a = (c536 a b) := rfl
theorem p1497 : (c478 a b) * TCGen.eval a b TCGen.B = (c537 a b) := rfl
theorem p1498 : (c537 a b) * TCGen.eval a b TCGen.b = (c478 a b) := tc_inv a b (p1497 a b)
theorem p1500 : (c166 a b) * TCGen.eval a b TCGen.a = (c6 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p426 a b)) (p428 a b)) (path_nil a b (c6 a b)) rfl
theorem p1501 : (c166 a b) = (c11 a b) := tc_col_i a b (p1500 a b) (p27 a b) rfl
theorem p1502 : (c11 a b) = (c166 a b) := tc_sym (p1501 a b)
theorem p1503 : (c166 a b) = (c11 a b) := tc_sym (p1502 a b)
theorem p1504 : (c11 a b) = (c166 a b) := tc_sym (p1503 a b)
theorem p1505 : (c23 a b) = (c165 a b) := tc_col a b (p1504 a b) (p55 a b) (p429 a b)
theorem p1506 : (c165 a b) = (c23 a b) := tc_sym (p1505 a b)
theorem p1507 : (c11 a b) = (c166 a b) := tc_sym (p1503 a b)
theorem p1508 : (c10 a b) = (c167 a b) := tc_col a b (p1507 a b) (p25 a b) (p430 a b)
theorem p1509 : (c167 a b) = (c10 a b) := tc_sym (p1508 a b)
theorem p1510 : (c23 a b) = (c165 a b) := tc_sym (p1506 a b)
theorem p1511 : (c58 a b) = (c48 a b) := tc_col a b (p1510 a b) (p146 a b) (p427 a b)
theorem p1512 : (c48 a b) = (c58 a b) := tc_sym (p1511 a b)
theorem p1513 : (c58 a b) = (c48 a b) := tc_sym (p1512 a b)
theorem p1514 : (c23 a b) = (c165 a b) := tc_sym (p1506 a b)
theorem p1515 : (c22 a b) = (c245 a b) := tc_col a b (p1514 a b) (p53 a b) (p629 a b)
theorem p1516 : (c245 a b) = (c22 a b) := tc_sym (p1515 a b)
theorem p1517 : (c10 a b) = (c167 a b) := tc_sym (p1509 a b)
theorem p1518 : (c138 a b) = (c168 a b) := tc_col a b (p1517 a b) (p342 a b) (p432 a b)
theorem p1519 : (c168 a b) = (c138 a b) := tc_sym (p1518 a b)
theorem p1520 : (c48 a b) = (c58 a b) := tc_sym (p1513 a b)
theorem p1521 : (c48 a b) * TCGen.eval a b TCGen.a = (c23 a b) := tc_cong a b (p1520 a b) (p145 a b) rfl
theorem p1522 : (c23 a b) * TCGen.eval a b TCGen.A = (c48 a b) := tc_inv a b (p1521 a b)
theorem p1523 : (c48 a b) = (c58 a b) := tc_sym (p1513 a b)
theorem p1524 : (c390 a b) = (c496 a b) := tc_col a b (p1523 a b) (p1006 a b) (p1392 a b)
theorem p1525 : (c496 a b) = (c390 a b) := tc_sym (p1524 a b)
theorem p1526 : (c48 a b) = (c58 a b) := tc_sym (p1513 a b)
theorem p1527 : (c114 a b) = (c57 a b) := tc_col a b (p1526 a b) (p288 a b) (p144 a b)
theorem p1528 : (c57 a b) = (c114 a b) := tc_sym (p1527 a b)
theorem p1529 : (c114 a b) = (c57 a b) := tc_sym (p1528 a b)
theorem p1530 : (c22 a b) = (c245 a b) := tc_sym (p1516 a b)
theorem p1531 : (c22 a b) * TCGen.eval a b TCGen.a = (c246 a b) := tc_cong a b (p1530 a b) (p631 a b) rfl
theorem p1532 : (c246 a b) * TCGen.eval a b TCGen.A = (c22 a b) := tc_inv a b (p1531 a b)
theorem p1533 : (c138 a b) = (c168 a b) := tc_sym (p1519 a b)
theorem p1534 : (c138 a b) * TCGen.eval a b TCGen.a = (c169 a b) := tc_cong a b (p1533 a b) (p434 a b) rfl
theorem p1535 : (c169 a b) * TCGen.eval a b TCGen.A = (c138 a b) := tc_inv a b (p1534 a b)
theorem p1536 : (c390 a b) = (c496 a b) := tc_sym (p1525 a b)
theorem p1537 : (c390 a b) * TCGen.eval a b TCGen.A = (c495 a b) := tc_cong a b (p1536 a b) (p1390 a b) rfl
theorem p1538 : (c495 a b) * TCGen.eval a b TCGen.a = (c390 a b) := tc_inv a b (p1537 a b)
theorem p1539 : (c57 a b) = (c114 a b) := tc_sym (p1529 a b)
theorem p1540 : (c57 a b) * TCGen.eval a b TCGen.a = (c281 a b) := tc_cong a b (p1539 a b) (p738 a b) rfl
theorem p1541 : (c281 a b) * TCGen.eval a b TCGen.A = (c57 a b) := tc_inv a b (p1540 a b)
theorem p1542 : (c57 a b) = (c114 a b) := tc_sym (p1529 a b)
theorem p1543 : (c56 a b) = (c113 a b) := tc_col a b (p1542 a b) (p142 a b) (p286 a b)
theorem p1544 : (c113 a b) = (c56 a b) := tc_sym (p1543 a b)
theorem p1545 : (c57 a b) = (c114 a b) := tc_sym (p1529 a b)
theorem p1546 : (c57 a b) * TCGen.eval a b TCGen.b = (c48 a b) := tc_cong a b (p1545 a b) (p287 a b) rfl
theorem p1547 : (c48 a b) * TCGen.eval a b TCGen.B = (c57 a b) := tc_inv a b (p1546 a b)
theorem p1548 : (c57 a b) = (c114 a b) := tc_sym (p1529 a b)
theorem p1549 : (c57 a b) * TCGen.eval a b TCGen.B = (c401 a b) := tc_cong a b (p1548 a b) (p1033 a b) rfl
theorem p1550 : (c401 a b) * TCGen.eval a b TCGen.b = (c57 a b) := tc_inv a b (p1549 a b)
theorem p1551 : (c56 a b) = (c113 a b) := tc_sym (p1544 a b)
theorem p1552 : (c56 a b) * TCGen.eval a b TCGen.b = (c526 a b) := tc_cong a b (p1551 a b) (p1470 a b) rfl
theorem p1553 : (c526 a b) * TCGen.eval a b TCGen.B = (c56 a b) := tc_inv a b (p1552 a b)
theorem p1554 : (c56 a b) = (c113 a b) := tc_sym (p1544 a b)
theorem p1555 : (c56 a b) * TCGen.eval a b TCGen.B = (c112 a b) := tc_cong a b (p1554 a b) (p284 a b) rfl
theorem p1556 : (c112 a b) * TCGen.eval a b TCGen.b = (c56 a b) := tc_inv a b (p1555 a b)
theorem p1557 : (c390 a b) * TCGen.eval a b TCGen.a = (c538 a b) := rfl
theorem p1558 : (c538 a b) * TCGen.eval a b TCGen.A = (c390 a b) := tc_inv a b (p1557 a b)
theorem p1559 : (c538 a b) * TCGen.eval a b TCGen.b = (c455 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1006 a b)) (p1557 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p13 a b)) (p105 a b)) (p103 a b)) (p1243 a b)) rfl
theorem p1560 : (c455 a b) * TCGen.eval a b TCGen.B = (c538 a b) := tc_inv a b (p1559 a b)
theorem p1561 : (c447 a b) * TCGen.eval a b TCGen.a = (c539 a b) := rfl
theorem p1562 : (c539 a b) * TCGen.eval a b TCGen.A = (c447 a b) := tc_inv a b (p1561 a b)
theorem p1563 : (c539 a b) * TCGen.eval a b TCGen.a = (c540 a b) := rfl
theorem p1564 : (c540 a b) * TCGen.eval a b TCGen.A = (c539 a b) := tc_inv a b (p1563 a b)
theorem p1565 : (c540 a b) * TCGen.eval a b TCGen.b = (c541 a b) := rfl
theorem p1566 : (c541 a b) * TCGen.eval a b TCGen.B = (c540 a b) := tc_inv a b (p1565 a b)
theorem p1567 : (c541 a b) * TCGen.eval a b TCGen.a = (c502 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1521 a b)) (p1225 a b)) (p1561 a b)) (p1563 a b)) (p1565 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p13 a b)) (p105 a b)) (p206 a b)) (p204 a b)) (p1413 a b)) rfl
theorem p1568 : (c502 a b) * TCGen.eval a b TCGen.A = (c541 a b) := tc_inv a b (p1567 a b)
theorem p1569 : (c391 a b) * TCGen.eval a b TCGen.A = (c542 a b) := rfl
theorem p1570 : (c542 a b) * TCGen.eval a b TCGen.a = (c391 a b) := tc_inv a b (p1569 a b)
theorem p1571 : (c542 a b) * TCGen.eval a b TCGen.a = (c401 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1006 a b)) (p1537 a b)) (p1538 a b)) (p1008 a b)) (p1569 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1547 a b)) (p142 a b)) (p141 a b)) (p1549 a b)) rfl
theorem p1572 : (c391 a b) = (c401 a b) := tc_col a b rfl (p1570 a b) (p1571 a b)
theorem p1573 : (c401 a b) = (c391 a b) := tc_sym (p1572 a b)
theorem p1574 : (c391 a b) = (c401 a b) := tc_sym (p1573 a b)
theorem p1575 : (c392 a b) = (c57 a b) := tc_col a b (p1574 a b) (p1010 a b) (p1550 a b)
theorem p1576 : (c57 a b) = (c392 a b) := tc_sym (p1575 a b)
theorem p1577 : (c392 a b) = (c57 a b) := tc_sym (p1576 a b)
theorem p1578 : (c57 a b) = (c392 a b) := tc_sym (p1577 a b)
theorem p1579 : (c281 a b) = (c393 a b) := tc_col a b (p1578 a b) (p1540 a b) (p1012 a b)
theorem p1580 : (c393 a b) = (c281 a b) := tc_sym (p1579 a b)
theorem p1581 : (c57 a b) = (c392 a b) := tc_sym (p1577 a b)
theorem p1582 : (c57 a b) * TCGen.eval a b TCGen.B = (c391 a b) := tc_cong a b (p1581 a b) (p1011 a b) rfl
theorem p1583 : (c391 a b) * TCGen.eval a b TCGen.b = (c57 a b) := tc_inv a b (p1582 a b)
theorem p1584 : (c281 a b) = (c393 a b) := tc_sym (p1580 a b)
theorem p1585 : (c404 a b) = (c394 a b) := tc_col a b (p1584 a b) (p1042 a b) (p1014 a b)
theorem p1586 : (c394 a b) = (c404 a b) := tc_sym (p1585 a b)
theorem p1587 : (c404 a b) = (c394 a b) := tc_sym (p1586 a b)
theorem p1588 : (c394 a b) = (c404 a b) := tc_sym (p1587 a b)
theorem p1589 : (c394 a b) * TCGen.eval a b TCGen.B = (c281 a b) := tc_cong a b (p1588 a b) (p1043 a b) rfl
theorem p1590 : (c281 a b) * TCGen.eval a b TCGen.b = (c394 a b) := tc_inv a b (p1589 a b)
theorem p1591 : (c391 a b) * TCGen.eval a b TCGen.a = (c543 a b) := rfl
theorem p1592 : (c543 a b) * TCGen.eval a b TCGen.A = (c391 a b) := tc_inv a b (p1591 a b)
theorem p1593 : (c543 a b) * TCGen.eval a b TCGen.b = (c544 a b) := rfl
theorem p1594 : (c544 a b) * TCGen.eval a b TCGen.B = (c543 a b) := tc_inv a b (p1593 a b)
theorem p1595 : (c544 a b) * TCGen.eval a b TCGen.b = (c545 a b) := rfl
theorem p1596 : (c545 a b) * TCGen.eval a b TCGen.B = (c544 a b) := tc_inv a b (p1595 a b)
theorem p1597 : (c545 a b) * TCGen.eval a b TCGen.a = (c129 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1006 a b)) (p1008 a b)) (p1591 a b)) (p1593 a b)) (p1595 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p13 a b)) (p11 a b)) (p39 a b)) (p268 a b)) (p322 a b)) rfl
theorem p1598 : (c129 a b) * TCGen.eval a b TCGen.A = (c545 a b) := tc_inv a b (p1597 a b)
theorem p1599 : (c543 a b) * TCGen.eval a b TCGen.B = (c546 a b) := rfl
theorem p1600 : (c546 a b) * TCGen.eval a b TCGen.b = (c543 a b) := tc_inv a b (p1599 a b)
theorem p1601 : (c546 a b) * TCGen.eval a b TCGen.B = (c547 a b) := rfl
theorem p1602 : (c547 a b) * TCGen.eval a b TCGen.b = (c546 a b) := tc_inv a b (p1601 a b)
theorem p1603 : (c547 a b) * TCGen.eval a b TCGen.a = (c142 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1547 a b)) (p1582 a b)) (p1591 a b)) (p1599 a b)) (p1601 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p14 a b)) (p8 a b)) (p39 a b)) (p37 a b)) (p354 a b)) rfl
theorem p1604 : (c142 a b) * TCGen.eval a b TCGen.A = (c547 a b) := tc_inv a b (p1603 a b)
theorem p1605 : (c535 a b) * TCGen.eval a b TCGen.a = (c548 a b) := rfl
theorem p1606 : (c548 a b) * TCGen.eval a b TCGen.A = (c535 a b) := tc_inv a b (p1605 a b)
theorem p1607 : (c548 a b) * TCGen.eval a b TCGen.a = (c549 a b) := rfl
theorem p1608 : (c549 a b) * TCGen.eval a b TCGen.A = (c548 a b) := tc_inv a b (p1607 a b)
theorem p1609 : (c549 a b) * TCGen.eval a b TCGen.b = (c550 a b) := rfl
theorem p1611 : (c550 a b) * TCGen.eval a b TCGen.a = (c501 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1521 a b)) (p54 a b)) (p334 a b)) (p1491 a b)) (p1605 a b)) (p1607 a b)) (p1609 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p13 a b)) (p105 a b)) (p206 a b)) (p1308 a b)) (p887 a b)) (p1275 a b)) (p1408 a b)) rfl
theorem p1613 : (c539 a b) * TCGen.eval a b TCGen.b = (c551 a b) := rfl
theorem p1614 : (c551 a b) * TCGen.eval a b TCGen.B = (c539 a b) := tc_inv a b (p1613 a b)
theorem p1615 : (c551 a b) * TCGen.eval a b TCGen.A = (c552 a b) := rfl
theorem p1616 : (c552 a b) * TCGen.eval a b TCGen.a = (c551 a b) := tc_inv a b (p1615 a b)
theorem p1617 : (c551 a b) * TCGen.eval a b TCGen.a = (c112 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1521 a b)) (p1225 a b)) (p1354 a b)) (p1353 a b)) (p1561 a b)) (p1613 a b)) (p1615 a b)) (p1616 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1547 a b)) (p142 a b)) (p140 a b)) (p139 a b)) (p1555 a b)) rfl
theorem p1618 : (c112 a b) * TCGen.eval a b TCGen.A = (c551 a b) := tc_inv a b (p1617 a b)
theorem p1619 : (c446 a b) * TCGen.eval a b TCGen.a = (c553 a b) := rfl
theorem p1621 : (c553 a b) * TCGen.eval a b TCGen.a = (c554 a b) := rfl
theorem p1622 : (c554 a b) * TCGen.eval a b TCGen.A = (c553 a b) := tc_inv a b (p1621 a b)
theorem p1623 : (c554 a b) * TCGen.eval a b TCGen.b = (c555 a b) := rfl
theorem p1625 : (c555 a b) * TCGen.eval a b TCGen.b = (c556 a b) := rfl
theorem p1626 : (c556 a b) * TCGen.eval a b TCGen.B = (c555 a b) := tc_inv a b (p1625 a b)
theorem p1627 : (c556 a b) * TCGen.eval a b TCGen.a = (c557 a b) := rfl
theorem p1628 : (c557 a b) * TCGen.eval a b TCGen.A = (c556 a b) := tc_inv a b (p1627 a b)
theorem p1629 : (c557 a b) * TCGen.eval a b TCGen.a = (c440 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1521 a b)) (p1225 a b)) (p1223 a b)) (p1619 a b)) (p1621 a b)) (p1623 a b)) (p1625 a b)) (p1627 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p13 a b)) (p11 a b)) (p39 a b)) (p71 a b)) (p1094 a b)) (p1208 a b)) rfl
theorem p1630 : (c440 a b) * TCGen.eval a b TCGen.A = (c557 a b) := tc_inv a b (p1629 a b)
theorem p1631 : (c246 a b) * TCGen.eval a b TCGen.B = (c558 a b) := rfl
theorem p1632 : (c558 a b) * TCGen.eval a b TCGen.b = (c246 a b) := tc_inv a b (p1631 a b)
theorem p1633 : (c558 a b) * TCGen.eval a b TCGen.A = (c559 a b) := rfl
theorem p1634 : (c559 a b) * TCGen.eval a b TCGen.a = (c558 a b) := tc_inv a b (p1633 a b)
theorem p1635 : (c558 a b) * TCGen.eval a b TCGen.a = (c560 a b) := rfl
theorem p1636 : (c560 a b) * TCGen.eval a b TCGen.A = (c558 a b) := tc_inv a b (p1635 a b)
theorem p1637 : (c560 a b) * TCGen.eval a b TCGen.B = (c495 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1521 a b)) (p53 a b)) (p51 a b)) (p50 a b)) (p1531 a b)) (p1631 a b)) (p1633 a b)) (p1634 a b)) (p1635 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1006 a b)) (p1537 a b)) (p1388 a b)) (p1387 a b)) rfl
theorem p1638 : (c495 a b) * TCGen.eval a b TCGen.b = (c560 a b) := tc_inv a b (p1637 a b)
theorem p1639 : (c435 a b) * TCGen.eval a b TCGen.a = (c561 a b) := rfl
theorem p1640 : (c561 a b) * TCGen.eval a b TCGen.A = (c435 a b) := tc_inv a b (p1639 a b)
theorem p1641 : (c561 a b) * TCGen.eval a b TCGen.a = (c562 a b) := rfl
theorem p1643 : (c562 a b) * TCGen.eval a b TCGen.B = (c563 a b) := rfl
theorem p1645 : (c563 a b) * TCGen.eval a b TCGen.B = (c564 a b) := rfl
theorem p1646 : (c564 a b) * TCGen.eval a b TCGen.b = (c563 a b) := tc_inv a b (p1645 a b)
theorem p1647 : (c564 a b) * TCGen.eval a b TCGen.a = (c565 a b) := rfl
theorem p1648 : (c565 a b) * TCGen.eval a b TCGen.A = (c564 a b) := tc_inv a b (p1647 a b)
theorem p1649 : (c565 a b) * TCGen.eval a b TCGen.a = (c429 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1521 a b)) (p53 a b)) (p1197 a b)) (p1639 a b)) (p1641 a b)) (p1643 a b)) (p1645 a b)) (p1647 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p14 a b)) (p8 a b)) (p39 a b)) (p71 a b)) (p69 a b)) (p1182 a b)) rfl
theorem p1650 : (c429 a b) * TCGen.eval a b TCGen.A = (c565 a b) := tc_inv a b (p1649 a b)
theorem p1651 : (c538 a b) * TCGen.eval a b TCGen.B = (c566 a b) := rfl
theorem p1653 : (c566 a b) * TCGen.eval a b TCGen.a = (c567 a b) := rfl
theorem p1654 : (c567 a b) * TCGen.eval a b TCGen.A = (c566 a b) := tc_inv a b (p1653 a b)
theorem p1655 : (c567 a b) * TCGen.eval a b TCGen.b = (c568 a b) := rfl
theorem p1656 : (c568 a b) * TCGen.eval a b TCGen.B = (c567 a b) := tc_inv a b (p1655 a b)
theorem p1657 : (c568 a b) * TCGen.eval a b TCGen.a = (c569 a b) := rfl
theorem p1658 : (c569 a b) * TCGen.eval a b TCGen.A = (c568 a b) := tc_inv a b (p1657 a b)
theorem p1659 : (c569 a b) * TCGen.eval a b TCGen.B = (c570 a b) := rfl
theorem p1660 : (c570 a b) * TCGen.eval a b TCGen.b = (c569 a b) := tc_inv a b (p1659 a b)
theorem p1661 : (c570 a b) * TCGen.eval a b TCGen.a = (c571 a b) := rfl
theorem p1662 : (c571 a b) * TCGen.eval a b TCGen.A = (c570 a b) := tc_inv a b (p1661 a b)
theorem p1663 : (c571 a b) * TCGen.eval a b TCGen.b = (c572 a b) := rfl
theorem p1664 : (c572 a b) * TCGen.eval a b TCGen.B = (c571 a b) := tc_inv a b (p1663 a b)
theorem p1665 : (c572 a b) * TCGen.eval a b TCGen.a = (c399 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1006 a b)) (p1557 a b)) (p1651 a b)) (p1653 a b)) (p1655 a b)) (p1657 a b)) (p1659 a b)) (p1661 a b)) (p1663 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p14 a b)) (p7 a b)) (p123 a b)) (p484 a b)) (p1029 a b)) rfl
theorem p1666 : (c399 a b) * TCGen.eval a b TCGen.A = (c572 a b) := tc_inv a b (p1665 a b)
theorem p1667 : (c560 a b) * TCGen.eval a b TCGen.a = (c573 a b) := rfl
theorem p1668 : (c573 a b) * TCGen.eval a b TCGen.A = (c560 a b) := tc_inv a b (p1667 a b)
theorem p1669 : (c573 a b) * TCGen.eval a b TCGen.b = (c574 a b) := rfl
theorem p1670 : (c574 a b) * TCGen.eval a b TCGen.B = (c573 a b) := tc_inv a b (p1669 a b)
theorem p1671 : (c574 a b) * TCGen.eval a b TCGen.A = (c575 a b) := rfl
theorem p1672 : (c575 a b) * TCGen.eval a b TCGen.a = (c574 a b) := tc_inv a b (p1671 a b)
theorem p1673 : (c575 a b) * TCGen.eval a b TCGen.b = (c576 a b) := rfl
theorem p1674 : (c576 a b) * TCGen.eval a b TCGen.B = (c575 a b) := tc_inv a b (p1673 a b)
theorem p1675 : (c576 a b) * TCGen.eval a b TCGen.a = (c577 a b) := rfl
theorem p1676 : (c577 a b) * TCGen.eval a b TCGen.A = (c576 a b) := tc_inv a b (p1675 a b)
theorem p1677 : (c577 a b) * TCGen.eval a b TCGen.b = (c578 a b) := rfl
theorem p1678 : (c578 a b) * TCGen.eval a b TCGen.B = (c577 a b) := tc_inv a b (p1677 a b)
theorem p1679 : (c578 a b) * TCGen.eval a b TCGen.A = (c499 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1006 a b)) (p1537 a b)) (p1638 a b)) (p1667 a b)) (p1669 a b)) (p1671 a b)) (p1673 a b)) (p1675 a b)) (p1677 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p13 a b)) (p118 a b)) (p887 a b)) (p1275 a b)) (p1411 a b)) rfl
theorem p1680 : (c499 a b) * TCGen.eval a b TCGen.a = (c578 a b) := tc_inv a b (p1679 a b)
theorem p1681 : (c495 a b) * TCGen.eval a b TCGen.B = (c579 a b) := rfl
theorem p1682 : (c579 a b) * TCGen.eval a b TCGen.b = (c495 a b) := tc_inv a b (p1681 a b)
theorem p1683 : (c579 a b) * TCGen.eval a b TCGen.a = (c580 a b) := rfl
theorem p1684 : (c580 a b) * TCGen.eval a b TCGen.A = (c579 a b) := tc_inv a b (p1683 a b)
theorem p1685 : (c580 a b) * TCGen.eval a b TCGen.b = (c581 a b) := rfl
theorem p1686 : (c581 a b) * TCGen.eval a b TCGen.B = (c580 a b) := tc_inv a b (p1685 a b)
theorem p1687 : (c581 a b) * TCGen.eval a b TCGen.A = (c582 a b) := rfl
theorem p1689 : (c582 a b) * TCGen.eval a b TCGen.B = (c583 a b) := rfl
theorem p1691 : (c583 a b) * TCGen.eval a b TCGen.a = (c584 a b) := rfl
theorem p1693 : (c584 a b) * TCGen.eval a b TCGen.b = (c585 a b) := rfl
theorem p1694 : (c585 a b) * TCGen.eval a b TCGen.B = (c584 a b) := tc_inv a b (p1693 a b)
theorem p1695 : (c585 a b) * TCGen.eval a b TCGen.A = (c236 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1006 a b)) (p1537 a b)) (p1681 a b)) (p1683 a b)) (p1685 a b)) (p1687 a b)) (p1689 a b)) (p1691 a b)) (p1693 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p14 a b)) (p0 a b)) (p28 a b)) (p87 a b)) (p605 a b)) rfl
theorem p1696 : (c236 a b) * TCGen.eval a b TCGen.a = (c585 a b) := tc_inv a b (p1695 a b)
theorem p1697 : (c566 a b) * TCGen.eval a b TCGen.B = (c586 a b) := rfl
theorem p1698 : (c586 a b) * TCGen.eval a b TCGen.b = (c566 a b) := tc_inv a b (p1697 a b)
theorem p1699 : (c586 a b) * TCGen.eval a b TCGen.B = (c587 a b) := rfl
theorem p1700 : (c587 a b) * TCGen.eval a b TCGen.b = (c586 a b) := tc_inv a b (p1699 a b)
theorem p1701 : (c587 a b) * TCGen.eval a b TCGen.a = (c588 a b) := rfl
theorem p1702 : (c588 a b) * TCGen.eval a b TCGen.A = (c587 a b) := tc_inv a b (p1701 a b)
theorem p1703 : (c588 a b) * TCGen.eval a b TCGen.B = (c44 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p120 a b)) (p1547 a b)) (p1582 a b)) (p1009 a b)) (p1557 a b)) (p1651 a b)) (p1697 a b)) (p1699 a b)) (p1701 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c6 a b)) (p14 a b)) (p8 a b)) (p10 a b)) (p105 a b)) (p115 a b)) (p113 a b)) rfl
theorem p1704 : (c44 a b) * TCGen.eval a b TCGen.b = (c588 a b) := tc_inv a b (p1703 a b)
theorem p1705 : (c538 a b) * TCGen.eval a b TCGen.a = (c589 a b) := rfl
theorem p1708 : (c257 a b) * TCGen.eval a b TCGen.a = (c7 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p340 a b)) (p674 a b)) (path_nil a b (c7 a b)) rfl
theorem p1709 : (c257 a b) = (c31 a b) := tc_col_i a b (p1708 a b) (p72 a b) rfl
theorem p1710 : (c31 a b) = (c257 a b) := tc_sym (p1709 a b)
theorem p1711 : (c257 a b) = (c31 a b) := tc_sym (p1710 a b)
theorem p1712 : (c31 a b) = (c257 a b) := tc_sym (p1711 a b)
theorem p1713 : (c87 a b) = (c137 a b) := tc_col a b (p1712 a b) (p224 a b) (p675 a b)
theorem p1714 : (c137 a b) = (c87 a b) := tc_sym (p1713 a b)
theorem p1715 : (c31 a b) = (c257 a b) := tc_sym (p1711 a b)
theorem p1716 : (c85 a b) = (c258 a b) := tc_col a b (p1715 a b) (p227 a b) (p676 a b)
theorem p1717 : (c258 a b) = (c85 a b) := tc_sym (p1716 a b)
theorem p1718 : (c87 a b) = (c137 a b) := tc_sym (p1714 a b)
theorem p1719 : (c171 a b) = (c8 a b) := tc_col a b (p1718 a b) (p441 a b) (p341 a b)
theorem p1720 : (c8 a b) = (c171 a b) := tc_sym (p1719 a b)
theorem p1721 : (c171 a b) = (c8 a b) := tc_sym (p1720 a b)
theorem p1722 : (c87 a b) = (c137 a b) := tc_sym (p1714 a b)
theorem p1723 : (c148 a b) = (c329 a b) := tc_col a b (p1722 a b) (p372 a b) (p861 a b)
theorem p1724 : (c329 a b) = (c148 a b) := tc_sym (p1723 a b)
theorem p1725 : (c85 a b) = (c258 a b) := tc_sym (p1717 a b)
theorem p1726 : (c106 a b) = (c259 a b) := tc_col a b (p1725 a b) (p269 a b) (p678 a b)
theorem p1727 : (c259 a b) = (c106 a b) := tc_sym (p1726 a b)
theorem p1728 : (c8 a b) = (c171 a b) := tc_sym (p1721 a b)
theorem p1729 : (c8 a b) * TCGen.eval a b TCGen.a = (c87 a b) := tc_cong a b (p1728 a b) (p440 a b) rfl
theorem p1730 : (c87 a b) * TCGen.eval a b TCGen.A = (c8 a b) := tc_inv a b (p1729 a b)
theorem p1731 : (c8 a b) = (c171 a b) := tc_sym (p1721 a b)
theorem p1732 : (c9 a b) = (c170 a b) := tc_col a b (p1731 a b) (p20 a b) (p439 a b)
theorem p1733 : (c170 a b) = (c9 a b) := tc_sym (p1732 a b)
theorem p1734 : (c148 a b) = (c329 a b) := tc_sym (p1724 a b)
theorem p1735 : (c148 a b) * TCGen.eval a b TCGen.a = (c330 a b) := tc_cong a b (p1734 a b) (p863 a b) rfl
theorem p1736 : (c330 a b) * TCGen.eval a b TCGen.A = (c148 a b) := tc_inv a b (p1735 a b)
theorem p1737 : (c106 a b) = (c259 a b) := tc_sym (p1727 a b)
theorem p1738 : (c106 a b) * TCGen.eval a b TCGen.a = (c260 a b) := tc_cong a b (p1737 a b) (p680 a b) rfl
theorem p1739 : (c260 a b) * TCGen.eval a b TCGen.A = (c106 a b) := tc_inv a b (p1738 a b)
theorem p1740 : (c9 a b) = (c170 a b) := tc_sym (p1733 a b)
theorem p1741 : (c355 a b) = (c169 a b) := tc_col a b (p1740 a b) (p925 a b) (p437 a b)
theorem p1742 : (c169 a b) = (c355 a b) := tc_sym (p1741 a b)
theorem p1743 : (c355 a b) = (c169 a b) := tc_sym (p1742 a b)
theorem p1744 : (c169 a b) = (c355 a b) := tc_sym (p1743 a b)
theorem p1745 : (c169 a b) * TCGen.eval a b TCGen.a = (c9 a b) := tc_cong a b (p1744 a b) (p926 a b) rfl
theorem p1746 : (c9 a b) * TCGen.eval a b TCGen.A = (c169 a b) := tc_inv a b (p1745 a b)
theorem p1747 : (c97 a b) * TCGen.eval a b TCGen.B = (c590 a b) := rfl
theorem p1748 : (c590 a b) * TCGen.eval a b TCGen.b = (c97 a b) := tc_inv a b (p1747 a b)
theorem p1749 : (c590 a b) * TCGen.eval a b TCGen.a = (c157 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p247 a b)) (p249 a b)) (p1747 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p74 a b)) (p76 a b)) (p409 a b)) rfl
theorem p1750 : (c157 a b) * TCGen.eval a b TCGen.A = (c590 a b) := tc_inv a b (p1749 a b)
theorem p1751 : (c87 a b) * TCGen.eval a b TCGen.B = (c591 a b) := rfl
theorem p1752 : (c591 a b) * TCGen.eval a b TCGen.b = (c87 a b) := tc_inv a b (p1751 a b)
theorem p1753 : (c591 a b) * TCGen.eval a b TCGen.a = (c592 a b) := rfl
theorem p1754 : (c592 a b) * TCGen.eval a b TCGen.A = (c591 a b) := tc_inv a b (p1753 a b)
theorem p1755 : (c592 a b) * TCGen.eval a b TCGen.a = (c593 a b) := rfl
theorem p1756 : (c593 a b) * TCGen.eval a b TCGen.A = (c592 a b) := tc_inv a b (p1755 a b)
theorem p1757 : (c593 a b) * TCGen.eval a b TCGen.B = (c594 a b) := rfl
theorem p1758 : (c594 a b) * TCGen.eval a b TCGen.b = (c593 a b) := tc_inv a b (p1757 a b)
theorem p1759 : (c594 a b) * TCGen.eval a b TCGen.a = (c595 a b) := rfl
theorem p1760 : (c595 a b) * TCGen.eval a b TCGen.A = (c594 a b) := tc_inv a b (p1759 a b)
theorem p1761 : (c595 a b) * TCGen.eval a b TCGen.a = (c200 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p1729 a b)) (p1751 a b)) (p1753 a b)) (p1755 a b)) (p1757 a b)) (p1759 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p74 a b)) (p76 a b)) (p483 a b)) (p523 a b)) rfl
theorem p1762 : (c200 a b) * TCGen.eval a b TCGen.A = (c595 a b) := tc_inv a b (p1761 a b)
theorem p1763 : (c141 a b) * TCGen.eval a b TCGen.b = (c96 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p20 a b)) (p1746 a b)) (p1745 a b)) (p351 a b)) (p1438 a b)) (p1437 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p247 a b)) (p581 a b)) (p580 a b)) rfl
theorem p1764 : (c141 a b) = (c130 a b) := tc_col_i a b (p1763 a b) (p323 a b) rfl
theorem p1765 : (c130 a b) = (c141 a b) := tc_sym (p1764 a b)
theorem p1766 : (c141 a b) = (c130 a b) := tc_sym (p1765 a b)
theorem p1767 : (c130 a b) = (c141 a b) := tc_sym (p1766 a b)
theorem p1768 : (c130 a b) * TCGen.eval a b TCGen.A = (c512 a b) := tc_cong a b (p1767 a b) (p1438 a b) rfl
theorem p1769 : (c512 a b) * TCGen.eval a b TCGen.a = (c130 a b) := tc_inv a b (p1768 a b)
theorem p1770 : (c130 a b) = (c141 a b) := tc_sym (p1766 a b)
theorem p1771 : (c131 a b) = (c9 a b) := tc_col a b (p1770 a b) (p325 a b) (p352 a b)
theorem p1772 : (c9 a b) = (c131 a b) := tc_sym (p1771 a b)
theorem p1773 : (c131 a b) = (c9 a b) := tc_sym (p1772 a b)
theorem p1774 : (c9 a b) = (c131 a b) := tc_sym (p1773 a b)
theorem p1775 : (c10 a b) = (c132 a b) := tc_col a b (p1774 a b) (p22 a b) (p327 a b)
theorem p1776 : (c132 a b) = (c10 a b) := tc_sym (p1775 a b)
theorem p1777 : (c9 a b) = (c131 a b) := tc_sym (p1773 a b)
theorem p1778 : (c9 a b) * TCGen.eval a b TCGen.b = (c130 a b) := tc_cong a b (p1777 a b) (p326 a b) rfl
theorem p1779 : (c130 a b) * TCGen.eval a b TCGen.B = (c9 a b) := tc_inv a b (p1778 a b)
theorem p1780 : (c10 a b) = (c132 a b) := tc_sym (p1776 a b)
theorem p1781 : (c140 a b) = (c133 a b) := tc_col a b (p1780 a b) (p348 a b) (p329 a b)
theorem p1782 : (c133 a b) = (c140 a b) := tc_sym (p1781 a b)
theorem p1783 : (c140 a b) = (c133 a b) := tc_sym (p1782 a b)
theorem p1784 : (c133 a b) = (c140 a b) := tc_sym (p1783 a b)
theorem p1785 : (c416 a b) = (c414 a b) := tc_col a b (p1784 a b) (p1145 a b) (p1139 a b)
theorem p1786 : (c414 a b) = (c416 a b) := tc_sym (p1785 a b)
theorem p1787 : (c416 a b) = (c414 a b) := tc_sym (p1786 a b)
theorem p1788 : (c133 a b) = (c140 a b) := tc_sym (p1783 a b)
theorem p1789 : (c133 a b) * TCGen.eval a b TCGen.b = (c10 a b) := tc_cong a b (p1788 a b) (p349 a b) rfl
theorem p1790 : (c10 a b) * TCGen.eval a b TCGen.B = (c133 a b) := tc_inv a b (p1789 a b)
theorem p1791 : (c133 a b) = (c140 a b) := tc_sym (p1783 a b)
theorem p1792 : (c134 a b) = (c530 a b) := tc_col a b (p1791 a b) (p331 a b) (p1480 a b)
theorem p1793 : (c530 a b) = (c134 a b) := tc_sym (p1792 a b)
theorem p1794 : (c414 a b) = (c416 a b) := tc_sym (p1787 a b)
theorem p1795 : (c414 a b) * TCGen.eval a b TCGen.a = (c133 a b) := tc_cong a b (p1794 a b) (p1144 a b) rfl
theorem p1796 : (c133 a b) * TCGen.eval a b TCGen.A = (c414 a b) := tc_inv a b (p1795 a b)
theorem p1797 : (c414 a b) = (c416 a b) := tc_sym (p1787 a b)
theorem p1798 : (c414 a b) * TCGen.eval a b TCGen.b = (c415 a b) := tc_cong a b (p1797 a b) (p1143 a b) rfl
theorem p1799 : (c415 a b) * TCGen.eval a b TCGen.B = (c414 a b) := tc_inv a b (p1798 a b)
theorem p1800 : (c134 a b) = (c530 a b) := tc_sym (p1793 a b)
theorem p1801 : (c478 a b) = (c529 a b) := tc_col a b (p1800 a b) (p1336 a b) (p1478 a b)
theorem p1802 : (c529 a b) = (c478 a b) := tc_sym (p1801 a b)
theorem p1803 : (c478 a b) = (c529 a b) := tc_sym (p1802 a b)
theorem p1804 : (c537 a b) = (c528 a b) := tc_col a b (p1803 a b) (p1497 a b) (p1476 a b)
theorem p1805 : (c528 a b) = (c537 a b) := tc_sym (p1804 a b)
theorem p1806 : (c537 a b) = (c528 a b) := tc_sym (p1805 a b)
theorem p1807 : (c528 a b) = (c537 a b) := tc_sym (p1806 a b)
theorem p1808 : (c528 a b) * TCGen.eval a b TCGen.b = (c478 a b) := tc_cong a b (p1807 a b) (p1498 a b) rfl
theorem p1809 : (c478 a b) * TCGen.eval a b TCGen.B = (c528 a b) := tc_inv a b (p1808 a b)
theorem p1810 : (c130 a b) * TCGen.eval a b TCGen.a = (c596 a b) := rfl
theorem p1811 : (c596 a b) * TCGen.eval a b TCGen.A = (c130 a b) := tc_inv a b (p1810 a b)
theorem p1812 : (c596 a b) * TCGen.eval a b TCGen.b = (c597 a b) := rfl
theorem p1813 : (c597 a b) * TCGen.eval a b TCGen.B = (c596 a b) := tc_inv a b (p1812 a b)
theorem p1814 : (c597 a b) * TCGen.eval a b TCGen.b = (c598 a b) := rfl
theorem p1815 : (c598 a b) * TCGen.eval a b TCGen.B = (c597 a b) := tc_inv a b (p1814 a b)
theorem p1816 : (c598 a b) * TCGen.eval a b TCGen.a = (c239 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p20 a b)) (p1778 a b)) (p1810 a b)) (p1812 a b)) (p1814 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p17 a b)) (p28 a b)) (p87 a b)) (p185 a b)) (p612 a b)) rfl
theorem p1817 : (c239 a b) * TCGen.eval a b TCGen.A = (c598 a b) := tc_inv a b (p1816 a b)
theorem p1818 : (c596 a b) * TCGen.eval a b TCGen.B = (c599 a b) := rfl
theorem p1819 : (c599 a b) * TCGen.eval a b TCGen.b = (c596 a b) := tc_inv a b (p1818 a b)
theorem p1820 : (c599 a b) * TCGen.eval a b TCGen.B = (c600 a b) := rfl
theorem p1821 : (c600 a b) * TCGen.eval a b TCGen.b = (c599 a b) := tc_inv a b (p1820 a b)
theorem p1822 : (c600 a b) * TCGen.eval a b TCGen.a = (c235 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p247 a b)) (p323 a b)) (p1810 a b)) (p1818 a b)) (p1820 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p74 a b)) (p91 a b)) (p87 a b)) (p605 a b)) (p603 a b)) rfl
theorem p1823 : (c235 a b) * TCGen.eval a b TCGen.A = (c600 a b) := tc_inv a b (p1822 a b)
theorem p1824 : (c116 a b) * TCGen.eval a b TCGen.a = (c601 a b) := rfl
theorem p1825 : (c601 a b) * TCGen.eval a b TCGen.A = (c116 a b) := tc_inv a b (p1824 a b)
theorem p1826 : (c601 a b) * TCGen.eval a b TCGen.a = (c602 a b) := rfl
theorem p1827 : (c602 a b) * TCGen.eval a b TCGen.A = (c601 a b) := tc_inv a b (p1826 a b)
theorem p1828 : (c602 a b) * TCGen.eval a b TCGen.B = (c603 a b) := rfl
theorem p1829 : (c603 a b) * TCGen.eval a b TCGen.b = (c602 a b) := tc_inv a b (p1828 a b)
theorem p1830 : (c603 a b) * TCGen.eval a b TCGen.a = (c604 a b) := rfl
theorem p1831 : (c604 a b) * TCGen.eval a b TCGen.A = (c603 a b) := tc_inv a b (p1830 a b)
theorem p1832 : (c604 a b) * TCGen.eval a b TCGen.a = (c605 a b) := rfl
theorem p1833 : (c605 a b) * TCGen.eval a b TCGen.A = (c604 a b) := tc_inv a b (p1832 a b)
theorem p1834 : (c605 a b) * TCGen.eval a b TCGen.a = (c606 a b) := rfl
theorem p1835 : (c606 a b) * TCGen.eval a b TCGen.A = (c605 a b) := tc_inv a b (p1834 a b)
theorem p1836 : (c606 a b) * TCGen.eval a b TCGen.B = (c607 a b) := rfl
theorem p1837 : (c607 a b) * TCGen.eval a b TCGen.b = (c606 a b) := tc_inv a b (p1836 a b)
theorem p1838 : (c607 a b) * TCGen.eval a b TCGen.a = (c186 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p1729 a b)) (p225 a b)) (p289 a b)) (p291 a b)) (p1824 a b)) (p1826 a b)) (p1828 a b)) (p1830 a b)) (p1832 a b)) (p1834 a b)) (p1836 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p74 a b)) (p76 a b)) (p483 a b)) rfl
theorem p1839 : (c186 a b) * TCGen.eval a b TCGen.A = (c607 a b) := tc_inv a b (p1838 a b)
theorem p1840 : (c330 a b) * TCGen.eval a b TCGen.b = (c608 a b) := rfl
theorem p1841 : (c608 a b) * TCGen.eval a b TCGen.B = (c330 a b) := tc_inv a b (p1840 a b)
theorem p1842 : (c608 a b) * TCGen.eval a b TCGen.A = (c609 a b) := rfl
theorem p1843 : (c609 a b) * TCGen.eval a b TCGen.a = (c608 a b) := tc_inv a b (p1842 a b)
theorem p1844 : (c608 a b) * TCGen.eval a b TCGen.a = (c610 a b) := rfl
theorem p1845 : (c610 a b) * TCGen.eval a b TCGen.A = (c608 a b) := tc_inv a b (p1844 a b)
theorem p1846 : (c610 a b) * TCGen.eval a b TCGen.b = (c611 a b) := rfl
theorem p1847 : (c611 a b) * TCGen.eval a b TCGen.B = (c610 a b) := tc_inv a b (p1846 a b)
theorem p1848 : (c611 a b) * TCGen.eval a b TCGen.A = (c612 a b) := rfl
theorem p1849 : (c612 a b) * TCGen.eval a b TCGen.a = (c611 a b) := tc_inv a b (p1848 a b)
theorem p1850 : (c612 a b) * TCGen.eval a b TCGen.a = (c226 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p1729 a b)) (p372 a b)) (p370 a b)) (p369 a b)) (p1735 a b)) (p1840 a b)) (p1842 a b)) (p1843 a b)) (p1844 a b)) (p1846 a b)) (p1848 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p247 a b)) (p581 a b)) rfl
theorem p1851 : (c611 a b) = (c226 a b) := tc_col a b rfl (p1849 a b) (p1850 a b)
theorem p1852 : (c226 a b) = (c611 a b) := tc_sym (p1851 a b)
theorem p1853 : (c611 a b) = (c226 a b) := tc_sym (p1852 a b)
theorem p1854 : (c226 a b) = (c611 a b) := tc_sym (p1853 a b)
theorem p1855 : (c226 a b) * TCGen.eval a b TCGen.A = (c612 a b) := tc_cong a b (p1854 a b) (p1848 a b) rfl
theorem p1856 : (c612 a b) * TCGen.eval a b TCGen.a = (c226 a b) := tc_inv a b (p1855 a b)
theorem p1857 : (c226 a b) = (c611 a b) := tc_sym (p1853 a b)
theorem p1858 : (c226 a b) * TCGen.eval a b TCGen.B = (c610 a b) := tc_cong a b (p1857 a b) (p1847 a b) rfl
theorem p1859 : (c610 a b) * TCGen.eval a b TCGen.b = (c226 a b) := tc_inv a b (p1858 a b)
theorem p1860 : (c148 a b) * TCGen.eval a b TCGen.b = (c613 a b) := rfl
theorem p1861 : (c613 a b) * TCGen.eval a b TCGen.B = (c148 a b) := tc_inv a b (p1860 a b)
theorem p1862 : (c613 a b) * TCGen.eval a b TCGen.a = (c614 a b) := rfl
theorem p1863 : (c614 a b) * TCGen.eval a b TCGen.A = (c613 a b) := tc_inv a b (p1862 a b)
theorem p1864 : (c614 a b) * TCGen.eval a b TCGen.a = (c615 a b) := rfl
theorem p1865 : (c615 a b) * TCGen.eval a b TCGen.A = (c614 a b) := tc_inv a b (p1864 a b)
theorem p1866 : (c615 a b) * TCGen.eval a b TCGen.b = (c616 a b) := rfl
theorem p1867 : (c616 a b) * TCGen.eval a b TCGen.B = (c615 a b) := tc_inv a b (p1866 a b)
theorem p1868 : (c616 a b) * TCGen.eval a b TCGen.b = (c617 a b) := rfl
theorem p1869 : (c617 a b) * TCGen.eval a b TCGen.B = (c616 a b) := tc_inv a b (p1868 a b)
theorem p1870 : (c617 a b) * TCGen.eval a b TCGen.a = (c618 a b) := rfl
theorem p1871 : (c618 a b) * TCGen.eval a b TCGen.A = (c617 a b) := tc_inv a b (p1870 a b)
theorem p1872 : (c618 a b) * TCGen.eval a b TCGen.a = (c619 a b) := rfl
theorem p1873 : (c619 a b) * TCGen.eval a b TCGen.A = (c618 a b) := tc_inv a b (p1872 a b)
theorem p1874 : (c619 a b) * TCGen.eval a b TCGen.b = (c145 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p1729 a b)) (p372 a b)) (p1860 a b)) (p1862 a b)) (p1864 a b)) (p1866 a b)) (p1868 a b)) (p1870 a b)) (p1872 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p17 a b)) (p28 a b)) (p87 a b)) (p182 a b)) (p364 a b)) rfl
theorem p1875 : (c145 a b) * TCGen.eval a b TCGen.B = (c619 a b) := tc_inv a b (p1874 a b)
theorem p1876 : (c591 a b) * TCGen.eval a b TCGen.A = (c620 a b) := rfl
theorem p1877 : (c620 a b) * TCGen.eval a b TCGen.a = (c591 a b) := tc_inv a b (p1876 a b)
theorem p1878 : (c592 a b) * TCGen.eval a b TCGen.B = (c621 a b) := rfl
theorem p1879 : (c621 a b) * TCGen.eval a b TCGen.b = (c592 a b) := tc_inv a b (p1878 a b)
theorem p1880 : (c621 a b) * TCGen.eval a b TCGen.A = (c622 a b) := rfl
theorem p1881 : (c622 a b) * TCGen.eval a b TCGen.a = (c621 a b) := tc_inv a b (p1880 a b)
theorem p1882 : (c621 a b) * TCGen.eval a b TCGen.a = (c623 a b) := rfl
theorem p1883 : (c623 a b) * TCGen.eval a b TCGen.A = (c621 a b) := tc_inv a b (p1882 a b)
theorem p1884 : (c623 a b) * TCGen.eval a b TCGen.B = (c169 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p1729 a b)) (p1751 a b)) (p1876 a b)) (p1877 a b)) (p1753 a b)) (p1878 a b)) (p1880 a b)) (p1881 a b)) (p1882 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p20 a b)) (p1746 a b)) (p1535 a b)) (p1534 a b)) rfl
theorem p1885 : (c169 a b) * TCGen.eval a b TCGen.b = (c623 a b) := tc_inv a b (p1884 a b)
theorem p1886 : (c591 a b) * TCGen.eval a b TCGen.B = (c624 a b) := rfl
theorem p1887 : (c624 a b) * TCGen.eval a b TCGen.b = (c591 a b) := tc_inv a b (p1886 a b)
theorem p1888 : (c624 a b) * TCGen.eval a b TCGen.a = (c625 a b) := rfl
theorem p1890 : (c625 a b) * TCGen.eval a b TCGen.a = (c626 a b) := rfl
theorem p1892 : (c626 a b) * TCGen.eval a b TCGen.B = (c627 a b) := rfl
theorem p1894 : (c627 a b) * TCGen.eval a b TCGen.B = (c628 a b) := rfl
theorem p1895 : (c628 a b) * TCGen.eval a b TCGen.b = (c627 a b) := tc_inv a b (p1894 a b)
theorem p1896 : (c628 a b) * TCGen.eval a b TCGen.a = (c629 a b) := rfl
theorem p1897 : (c629 a b) * TCGen.eval a b TCGen.A = (c628 a b) := tc_inv a b (p1896 a b)
theorem p1898 : (c629 a b) * TCGen.eval a b TCGen.a = (c630 a b) := rfl
theorem p1899 : (c630 a b) * TCGen.eval a b TCGen.A = (c629 a b) := tc_inv a b (p1898 a b)
theorem p1900 : (c630 a b) * TCGen.eval a b TCGen.B = (c631 a b) := rfl
theorem p1901 : (c631 a b) * TCGen.eval a b TCGen.b = (c630 a b) := tc_inv a b (p1900 a b)
theorem p1902 : (c631 a b) * TCGen.eval a b TCGen.B = (c72 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p1729 a b)) (p1751 a b)) (p1886 a b)) (p1888 a b)) (p1890 a b)) (p1892 a b)) (p1894 a b)) (p1896 a b)) (p1898 a b)) (p1900 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p74 a b)) (p91 a b)) (p87 a b)) (p182 a b)) rfl
theorem p1903 : (c72 a b) * TCGen.eval a b TCGen.b = (c631 a b) := tc_inv a b (p1902 a b)
theorem p1904 : (c133 a b) * TCGen.eval a b TCGen.a = (c632 a b) := rfl
theorem p1905 : (c632 a b) * TCGen.eval a b TCGen.A = (c133 a b) := tc_inv a b (p1904 a b)
theorem p1906 : (c632 a b) * TCGen.eval a b TCGen.b = (c633 a b) := rfl
theorem p1907 : (c633 a b) * TCGen.eval a b TCGen.B = (c632 a b) := tc_inv a b (p1906 a b)
theorem p1908 : (c633 a b) * TCGen.eval a b TCGen.a = (c634 a b) := rfl
theorem p1909 : (c634 a b) * TCGen.eval a b TCGen.A = (c633 a b) := tc_inv a b (p1908 a b)
theorem p1910 : (c634 a b) * TCGen.eval a b TCGen.B = (c635 a b) := rfl
theorem p1911 : (c635 a b) * TCGen.eval a b TCGen.b = (c634 a b) := tc_inv a b (p1910 a b)
theorem p1912 : (c635 a b) * TCGen.eval a b TCGen.a = (c636 a b) := rfl
theorem p1913 : (c636 a b) * TCGen.eval a b TCGen.A = (c635 a b) := tc_inv a b (p1912 a b)
theorem p1914 : (c636 a b) * TCGen.eval a b TCGen.b = (c637 a b) := rfl
theorem p1915 : (c637 a b) * TCGen.eval a b TCGen.B = (c636 a b) := tc_inv a b (p1914 a b)
theorem p1916 : (c637 a b) * TCGen.eval a b TCGen.a = (c638 a b) := rfl
theorem p1917 : (c638 a b) * TCGen.eval a b TCGen.A = (c637 a b) := tc_inv a b (p1916 a b)
theorem p1918 : (c638 a b) * TCGen.eval a b TCGen.B = (c639 a b) := rfl
theorem p1919 : (c639 a b) * TCGen.eval a b TCGen.b = (c638 a b) := tc_inv a b (p1918 a b)
theorem p1920 : (c639 a b) * TCGen.eval a b TCGen.a = (c153 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p20 a b)) (p22 a b)) (p1790 a b)) (p1904 a b)) (p1906 a b)) (p1908 a b)) (p1910 a b)) (p1912 a b)) (p1914 a b)) (p1916 a b)) (p1918 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p74 a b)) (p76 a b)) (p399 a b)) rfl
theorem p1921 : (c153 a b) * TCGen.eval a b TCGen.A = (c639 a b) := tc_inv a b (p1920 a b)
theorem p1922 : (c623 a b) * TCGen.eval a b TCGen.a = (c640 a b) := rfl
theorem p1923 : (c640 a b) * TCGen.eval a b TCGen.A = (c623 a b) := tc_inv a b (p1922 a b)
theorem p1924 : (c640 a b) * TCGen.eval a b TCGen.b = (c641 a b) := rfl
theorem p1925 : (c641 a b) * TCGen.eval a b TCGen.B = (c640 a b) := tc_inv a b (p1924 a b)
theorem p1926 : (c641 a b) * TCGen.eval a b TCGen.A = (c642 a b) := rfl
theorem p1927 : (c642 a b) * TCGen.eval a b TCGen.a = (c641 a b) := tc_inv a b (p1926 a b)
theorem p1928 : (c642 a b) * TCGen.eval a b TCGen.b = (c643 a b) := rfl
theorem p1929 : (c643 a b) * TCGen.eval a b TCGen.B = (c642 a b) := tc_inv a b (p1928 a b)
theorem p1930 : (c643 a b) * TCGen.eval a b TCGen.a = (c644 a b) := rfl
theorem p1931 : (c644 a b) * TCGen.eval a b TCGen.A = (c643 a b) := tc_inv a b (p1930 a b)
theorem p1932 : (c644 a b) * TCGen.eval a b TCGen.b = (c324 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p20 a b)) (p1746 a b)) (p1885 a b)) (p1922 a b)) (p1924 a b)) (p1926 a b)) (p1928 a b)) (p1930 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p17 a b)) (p2 a b)) (p56 a b)) (p207 a b)) (p462 a b)) (p846 a b)) rfl
theorem p1933 : (c324 a b) * TCGen.eval a b TCGen.B = (c644 a b) := tc_inv a b (p1932 a b)
theorem p1934 : (c169 a b) * TCGen.eval a b TCGen.B = (c645 a b) := rfl
theorem p1935 : (c645 a b) * TCGen.eval a b TCGen.b = (c169 a b) := tc_inv a b (p1934 a b)
theorem p1936 : (c645 a b) * TCGen.eval a b TCGen.a = (c646 a b) := rfl
theorem p1937 : (c646 a b) * TCGen.eval a b TCGen.A = (c645 a b) := tc_inv a b (p1936 a b)
theorem p1938 : (c646 a b) * TCGen.eval a b TCGen.b = (c647 a b) := rfl
theorem p1939 : (c647 a b) * TCGen.eval a b TCGen.B = (c646 a b) := tc_inv a b (p1938 a b)
theorem p1940 : (c647 a b) * TCGen.eval a b TCGen.A = (c648 a b) := rfl
theorem p1941 : (c648 a b) * TCGen.eval a b TCGen.a = (c647 a b) := tc_inv a b (p1940 a b)
theorem p1942 : (c648 a b) * TCGen.eval a b TCGen.B = (c649 a b) := rfl
theorem p1943 : (c649 a b) * TCGen.eval a b TCGen.b = (c648 a b) := tc_inv a b (p1942 a b)
theorem p1944 : (c649 a b) * TCGen.eval a b TCGen.a = (c650 a b) := rfl
theorem p1945 : (c650 a b) * TCGen.eval a b TCGen.A = (c649 a b) := tc_inv a b (p1944 a b)
theorem p1946 : (c650 a b) * TCGen.eval a b TCGen.b = (c651 a b) := rfl
theorem p1947 : (c651 a b) * TCGen.eval a b TCGen.B = (c650 a b) := tc_inv a b (p1946 a b)
theorem p1948 : (c651 a b) * TCGen.eval a b TCGen.A = (c652 a b) := rfl
theorem p1949 : (c652 a b) * TCGen.eval a b TCGen.a = (c651 a b) := tc_inv a b (p1948 a b)
theorem p1950 : (c652 a b) * TCGen.eval a b TCGen.B = (c653 a b) := rfl
theorem p1951 : (c653 a b) * TCGen.eval a b TCGen.b = (c652 a b) := tc_inv a b (p1950 a b)
theorem p1952 : (c653 a b) * TCGen.eval a b TCGen.a = (c42 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p20 a b)) (p1746 a b)) (p1934 a b)) (p1936 a b)) (p1938 a b)) (p1940 a b)) (p1942 a b)) (p1944 a b)) (p1946 a b)) (p1948 a b)) (p1950 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p74 a b)) (p92 a b)) (p106 a b)) rfl
theorem p1953 : (c42 a b) * TCGen.eval a b TCGen.A = (c653 a b) := tc_inv a b (p1952 a b)
theorem p1954 : (c98 a b) * TCGen.eval a b TCGen.b = (c654 a b) := rfl
theorem p1955 : (c654 a b) * TCGen.eval a b TCGen.B = (c98 a b) := tc_inv a b (p1954 a b)
theorem p1956 : (c654 a b) * TCGen.eval a b TCGen.b = (c655 a b) := rfl
theorem p1957 : (c655 a b) * TCGen.eval a b TCGen.B = (c654 a b) := tc_inv a b (p1956 a b)
theorem p1958 : (c655 a b) * TCGen.eval a b TCGen.a = (c656 a b) := rfl
theorem p1959 : (c656 a b) * TCGen.eval a b TCGen.A = (c655 a b) := tc_inv a b (p1958 a b)
theorem p1960 : (c656 a b) * TCGen.eval a b TCGen.b = (c152 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p18 a b)) (p20 a b)) (p1778 a b)) (p324 a b)) (p249 a b)) (p251 a b)) (p1954 a b)) (p1956 a b)) (p1958 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c7 a b)) (p17 a b)) (p28 a b)) (p90 a b)) (p76 a b)) (p399 a b)) (p397 a b)) rfl
theorem p1961 : (c152 a b) * TCGen.eval a b TCGen.B = (c656 a b) := tc_inv a b (p1960 a b)
theorem p1962 : (c97 a b) * TCGen.eval a b TCGen.a = (c657 a b) := rfl
theorem p1963 : (c657 a b) * TCGen.eval a b TCGen.A = (c97 a b) := tc_inv a b (p1962 a b)
theorem p1964 : (c157 a b) * TCGen.eval a b TCGen.a = (c658 a b) := rfl
theorem p1965 : (c658 a b) * TCGen.eval a b TCGen.A = (c157 a b) := tc_inv a b (p1964 a b)
theorem p1967 : (c590 a b) * TCGen.eval a b TCGen.B = (c659 a b) := rfl
theorem p1968 : (c659 a b) * TCGen.eval a b TCGen.b = (c590 a b) := tc_inv a b (p1967 a b)
theorem p1970 : (c260 a b) * TCGen.eval a b TCGen.b = (c660 a b) := rfl
theorem p1972 : (c660 a b) * TCGen.eval a b TCGen.a = (c661 a b) := rfl
theorem p1973 : (c661 a b) * TCGen.eval a b TCGen.A = (c660 a b) := tc_inv a b (p1972 a b)
theorem p1974 : (c661 a b) * TCGen.eval a b TCGen.a = (c662 a b) := rfl
theorem p1975 : (c662 a b) * TCGen.eval a b TCGen.A = (c661 a b) := tc_inv a b (p1974 a b)
theorem p1976 : (c662 a b) * TCGen.eval a b TCGen.b = (c612 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p225 a b)) (p227 a b)) (p269 a b)) (p1738 a b)) (p1970 a b)) (p1972 a b)) (p1974 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p247 a b)) (p581 a b)) (p1855 a b)) rfl
theorem p1977 : (c612 a b) * TCGen.eval a b TCGen.B = (c662 a b) := tc_inv a b (p1976 a b)
theorem p1978 : (c601 a b) * TCGen.eval a b TCGen.B = (c663 a b) := rfl
theorem p1979 : (c663 a b) * TCGen.eval a b TCGen.b = (c601 a b) := tc_inv a b (p1978 a b)
theorem p1980 : (c663 a b) * TCGen.eval a b TCGen.a = (c664 a b) := rfl
theorem p1981 : (c664 a b) * TCGen.eval a b TCGen.A = (c663 a b) := tc_inv a b (p1980 a b)
theorem p1982 : (c664 a b) * TCGen.eval a b TCGen.a = (c665 a b) := rfl
theorem p1983 : (c665 a b) * TCGen.eval a b TCGen.A = (c664 a b) := tc_inv a b (p1982 a b)
theorem p1984 : (c665 a b) * TCGen.eval a b TCGen.B = (c138 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p225 a b)) (p289 a b)) (p291 a b)) (p1824 a b)) (p1978 a b)) (p1980 a b)) (p1982 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p20 a b)) (p1746 a b)) (p1535 a b)) rfl
theorem p1985 : (c138 a b) * TCGen.eval a b TCGen.b = (c665 a b) := tc_inv a b (p1984 a b)
theorem p1986 : (c613 a b) * TCGen.eval a b TCGen.A = (c666 a b) := rfl
theorem p1987 : (c666 a b) * TCGen.eval a b TCGen.a = (c613 a b) := tc_inv a b (p1986 a b)
theorem p1988 : (c666 a b) * TCGen.eval a b TCGen.a = (c624 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p372 a b)) (p370 a b)) (p369 a b)) (p1860 a b)) (p1986 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p1751 a b)) (p1876 a b)) (p1877 a b)) (p1886 a b)) rfl
theorem p1989 : (c613 a b) = (c624 a b) := tc_col a b rfl (p1987 a b) (p1988 a b)
theorem p1990 : (c624 a b) = (c613 a b) := tc_sym (p1989 a b)
theorem p1991 : (c613 a b) = (c624 a b) := tc_sym (p1990 a b)
theorem p1992 : (c614 a b) = (c625 a b) := tc_col a b (p1991 a b) (p1862 a b) (p1888 a b)
theorem p1993 : (c625 a b) = (c614 a b) := tc_sym (p1992 a b)
theorem p1994 : (c613 a b) = (c624 a b) := tc_sym (p1990 a b)
theorem p1995 : (c613 a b) * TCGen.eval a b TCGen.b = (c591 a b) := tc_cong a b (p1994 a b) (p1887 a b) rfl
theorem p1996 : (c591 a b) * TCGen.eval a b TCGen.B = (c613 a b) := tc_inv a b (p1995 a b)
theorem p1997 : (c614 a b) = (c625 a b) := tc_sym (p1993 a b)
theorem p1998 : (c615 a b) = (c626 a b) := tc_col a b (p1997 a b) (p1864 a b) (p1890 a b)
theorem p1999 : (c626 a b) = (c615 a b) := tc_sym (p1998 a b)
theorem p2000 : (c615 a b) = (c626 a b) := tc_sym (p1999 a b)
theorem p2001 : (c615 a b) * TCGen.eval a b TCGen.B = (c627 a b) := tc_cong a b (p2000 a b) (p1892 a b) rfl
theorem p2002 : (c627 a b) * TCGen.eval a b TCGen.b = (c615 a b) := tc_inv a b (p2001 a b)
theorem p2003 : (c614 a b) * TCGen.eval a b TCGen.b = (c667 a b) := rfl
theorem p2004 : (c667 a b) * TCGen.eval a b TCGen.B = (c614 a b) := tc_inv a b (p2003 a b)
theorem p2005 : (c667 a b) * TCGen.eval a b TCGen.b = (c668 a b) := rfl
theorem p2006 : (c668 a b) * TCGen.eval a b TCGen.B = (c667 a b) := tc_inv a b (p2005 a b)
theorem p2007 : (c668 a b) * TCGen.eval a b TCGen.a = (c669 a b) := rfl
theorem p2008 : (c669 a b) * TCGen.eval a b TCGen.A = (c668 a b) := tc_inv a b (p2007 a b)
theorem p2009 : (c669 a b) * TCGen.eval a b TCGen.b = (c511 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p372 a b)) (p1860 a b)) (p1862 a b)) (p2003 a b)) (p2005 a b)) (p2007 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p247 a b)) (p323 a b)) (p1768 a b)) (p1436 a b)) rfl
theorem p2010 : (c511 a b) * TCGen.eval a b TCGen.B = (c669 a b) := tc_inv a b (p2009 a b)
theorem p2011 : (c614 a b) * TCGen.eval a b TCGen.B = (c670 a b) := rfl
theorem p2012 : (c670 a b) * TCGen.eval a b TCGen.b = (c614 a b) := tc_inv a b (p2011 a b)
theorem p2013 : (c670 a b) * TCGen.eval a b TCGen.B = (c671 a b) := rfl
theorem p2014 : (c671 a b) * TCGen.eval a b TCGen.b = (c670 a b) := tc_inv a b (p2013 a b)
theorem p2015 : (c671 a b) * TCGen.eval a b TCGen.a = (c672 a b) := rfl
theorem p2016 : (c672 a b) * TCGen.eval a b TCGen.A = (c671 a b) := tc_inv a b (p2015 a b)
theorem p2017 : (c672 a b) * TCGen.eval a b TCGen.B = (c673 a b) := rfl
theorem p2018 : (c673 a b) * TCGen.eval a b TCGen.b = (c672 a b) := tc_inv a b (p2017 a b)
theorem p2019 : (c673 a b) * TCGen.eval a b TCGen.B = (c512 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p1751 a b)) (p1996 a b)) (p1862 a b)) (p2011 a b)) (p2013 a b)) (p2015 a b)) (p2017 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p20 a b)) (p1778 a b)) (p1768 a b)) rfl
theorem p2020 : (c512 a b) * TCGen.eval a b TCGen.b = (c673 a b) := tc_inv a b (p2019 a b)
theorem p2021 : (c356 a b) * TCGen.eval a b TCGen.a = (c674 a b) := rfl
theorem p2022 : (c674 a b) * TCGen.eval a b TCGen.A = (c356 a b) := tc_inv a b (p2021 a b)
theorem p2023 : (c674 a b) * TCGen.eval a b TCGen.b = (c675 a b) := rfl
theorem p2025 : (c675 a b) * TCGen.eval a b TCGen.a = (c676 a b) := rfl
theorem p2027 : (c676 a b) * TCGen.eval a b TCGen.a = (c677 a b) := rfl
theorem p2029 : (c677 a b) * TCGen.eval a b TCGen.a = (c678 a b) := rfl
theorem p2030 : (c678 a b) * TCGen.eval a b TCGen.A = (c677 a b) := tc_inv a b (p2029 a b)
theorem p2031 : (c678 a b) * TCGen.eval a b TCGen.b = (c679 a b) := rfl
theorem p2032 : (c679 a b) * TCGen.eval a b TCGen.B = (c678 a b) := tc_inv a b (p2031 a b)
theorem p2033 : (c679 a b) * TCGen.eval a b TCGen.a = (c612 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p225 a b)) (p73 a b)) (p74 a b)) (p92 a b)) (p928 a b)) (p2021 a b)) (p2023 a b)) (p2025 a b)) (p2027 a b)) (p2029 a b)) (p2031 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p247 a b)) (p581 a b)) (p1855 a b)) rfl
theorem p2034 : (c612 a b) * TCGen.eval a b TCGen.A = (c679 a b) := tc_inv a b (p2033 a b)
theorem p2035 : (c107 a b) * TCGen.eval a b TCGen.a = (c680 a b) := rfl
theorem p2036 : (c680 a b) * TCGen.eval a b TCGen.A = (c107 a b) := tc_inv a b (p2035 a b)
theorem p2037 : (c680 a b) * TCGen.eval a b TCGen.b = (c681 a b) := rfl
theorem p2038 : (c681 a b) * TCGen.eval a b TCGen.B = (c680 a b) := tc_inv a b (p2037 a b)
theorem p2039 : (c681 a b) * TCGen.eval a b TCGen.A = (c682 a b) := rfl
theorem p2040 : (c682 a b) * TCGen.eval a b TCGen.a = (c681 a b) := tc_inv a b (p2039 a b)
theorem p2041 : (c682 a b) * TCGen.eval a b TCGen.a = (c620 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p225 a b)) (p227 a b)) (p214 a b)) (p213 a b)) (p269 a b)) (p271 a b)) (p273 a b)) (p274 a b)) (p2035 a b)) (p2037 a b)) (p2039 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p1751 a b)) (p1876 a b)) rfl
theorem p2042 : (c681 a b) = (c620 a b) := tc_col a b rfl (p2040 a b) (p2041 a b)
theorem p2043 : (c620 a b) = (c681 a b) := tc_sym (p2042 a b)
theorem p2044 : (c681 a b) = (c620 a b) := tc_sym (p2043 a b)
theorem p2045 : (c620 a b) = (c681 a b) := tc_sym (p2044 a b)
theorem p2046 : (c620 a b) * TCGen.eval a b TCGen.A = (c682 a b) := tc_cong a b (p2045 a b) (p2039 a b) rfl
theorem p2047 : (c682 a b) * TCGen.eval a b TCGen.a = (c620 a b) := tc_inv a b (p2046 a b)
theorem p2048 : (c620 a b) = (c681 a b) := tc_sym (p2044 a b)
theorem p2049 : (c620 a b) * TCGen.eval a b TCGen.B = (c680 a b) := tc_cong a b (p2048 a b) (p2038 a b) rfl
theorem p2050 : (c680 a b) * TCGen.eval a b TCGen.b = (c620 a b) := tc_inv a b (p2049 a b)
theorem p2051 : (c241 a b) * TCGen.eval a b TCGen.a = (c683 a b) := rfl
theorem p2053 : (c683 a b) * TCGen.eval a b TCGen.a = (c684 a b) := rfl
theorem p2054 : (c684 a b) * TCGen.eval a b TCGen.A = (c683 a b) := tc_inv a b (p2053 a b)
theorem p2055 : (c684 a b) * TCGen.eval a b TCGen.b = (c685 a b) := rfl
theorem p2056 : (c685 a b) * TCGen.eval a b TCGen.B = (c684 a b) := tc_inv a b (p2055 a b)
theorem p2057 : (c685 a b) * TCGen.eval a b TCGen.b = (c686 a b) := rfl
theorem p2058 : (c686 a b) * TCGen.eval a b TCGen.B = (c685 a b) := tc_inv a b (p2057 a b)
theorem p2059 : (c686 a b) * TCGen.eval a b TCGen.a = (c687 a b) := rfl
theorem p2060 : (c687 a b) * TCGen.eval a b TCGen.A = (c686 a b) := tc_inv a b (p2059 a b)
theorem p2061 : (c687 a b) * TCGen.eval a b TCGen.a = (c688 a b) := rfl
theorem p2062 : (c688 a b) * TCGen.eval a b TCGen.A = (c687 a b) := tc_inv a b (p2061 a b)
theorem p2063 : (c688 a b) * TCGen.eval a b TCGen.b = (c689 a b) := rfl
theorem p2064 : (c689 a b) * TCGen.eval a b TCGen.B = (c688 a b) := tc_inv a b (p2063 a b)
theorem p2065 : (c689 a b) * TCGen.eval a b TCGen.b = (c690 a b) := rfl
theorem p2066 : (c690 a b) * TCGen.eval a b TCGen.B = (c689 a b) := tc_inv a b (p2065 a b)
theorem p2067 : (c690 a b) * TCGen.eval a b TCGen.a = (c512 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p225 a b)) (p227 a b)) (p618 a b)) (p2051 a b)) (p2053 a b)) (p2055 a b)) (p2057 a b)) (p2059 a b)) (p2061 a b)) (p2063 a b)) (p2065 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p247 a b)) (p323 a b)) (p1768 a b)) rfl
theorem p2068 : (c512 a b) * TCGen.eval a b TCGen.A = (c690 a b) := tc_inv a b (p2067 a b)
theorem p2069 : (c116 a b) * TCGen.eval a b TCGen.B = (c691 a b) := rfl
theorem p2070 : (c691 a b) * TCGen.eval a b TCGen.b = (c116 a b) := tc_inv a b (p2069 a b)
theorem p2071 : (c691 a b) * TCGen.eval a b TCGen.A = (c692 a b) := rfl
theorem p2072 : (c692 a b) * TCGen.eval a b TCGen.a = (c691 a b) := tc_inv a b (p2071 a b)
theorem p2073 : (c691 a b) * TCGen.eval a b TCGen.a = (c693 a b) := rfl
theorem p2074 : (c693 a b) * TCGen.eval a b TCGen.A = (c691 a b) := tc_inv a b (p2073 a b)
theorem p2075 : (c693 a b) * TCGen.eval a b TCGen.B = (c147 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p225 a b)) (p289 a b)) (p543 a b)) (p542 a b)) (p291 a b)) (p2069 a b)) (p2071 a b)) (p2072 a b)) (p2073 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p372 a b)) (p370 a b)) (p368 a b)) (p367 a b)) rfl
theorem p2076 : (c147 a b) * TCGen.eval a b TCGen.b = (c693 a b) := tc_inv a b (p2075 a b)
theorem p2077 : (c231 a b) * TCGen.eval a b TCGen.a = (c694 a b) := rfl
theorem p2078 : (c694 a b) * TCGen.eval a b TCGen.A = (c231 a b) := tc_inv a b (p2077 a b)
theorem p2079 : (c694 a b) * TCGen.eval a b TCGen.a = (c695 a b) := rfl
theorem p2081 : (c695 a b) * TCGen.eval a b TCGen.B = (c696 a b) := rfl
theorem p2083 : (c696 a b) * TCGen.eval a b TCGen.B = (c697 a b) := rfl
theorem p2084 : (c697 a b) * TCGen.eval a b TCGen.b = (c696 a b) := tc_inv a b (p2083 a b)
theorem p2085 : (c697 a b) * TCGen.eval a b TCGen.a = (c698 a b) := rfl
theorem p2087 : (c698 a b) * TCGen.eval a b TCGen.a = (c699 a b) := rfl
theorem p2089 : (c699 a b) * TCGen.eval a b TCGen.B = (c700 a b) := rfl
theorem p2090 : (c700 a b) * TCGen.eval a b TCGen.b = (c699 a b) := tc_inv a b (p2089 a b)
theorem p2091 : (c700 a b) * TCGen.eval a b TCGen.B = (c690 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p225 a b)) (p289 a b)) (p593 a b)) (p2077 a b)) (p2079 a b)) (p2081 a b)) (p2083 a b)) (p2085 a b)) (p2087 a b)) (p2089 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p20 a b)) (p1778 a b)) (p1768 a b)) (p2068 a b)) rfl
theorem p2092 : (c690 a b) * TCGen.eval a b TCGen.b = (c700 a b) := tc_inv a b (p2091 a b)
theorem p2093 : (c330 a b) * TCGen.eval a b TCGen.B = (c701 a b) := rfl
theorem p2094 : (c701 a b) * TCGen.eval a b TCGen.b = (c330 a b) := tc_inv a b (p2093 a b)
theorem p2095 : (c701 a b) * TCGen.eval a b TCGen.a = (c702 a b) := rfl
theorem p2096 : (c702 a b) * TCGen.eval a b TCGen.A = (c701 a b) := tc_inv a b (p2095 a b)
theorem p2097 : (c702 a b) * TCGen.eval a b TCGen.b = (c703 a b) := rfl
theorem p2098 : (c703 a b) * TCGen.eval a b TCGen.B = (c702 a b) := tc_inv a b (p2097 a b)
theorem p2099 : (c703 a b) * TCGen.eval a b TCGen.a = (c704 a b) := rfl
theorem p2100 : (c704 a b) * TCGen.eval a b TCGen.A = (c703 a b) := tc_inv a b (p2099 a b)
theorem p2101 : (c704 a b) * TCGen.eval a b TCGen.B = (c705 a b) := rfl
theorem p2102 : (c705 a b) * TCGen.eval a b TCGen.b = (c704 a b) := tc_inv a b (p2101 a b)
theorem p2103 : (c705 a b) * TCGen.eval a b TCGen.a = (c706 a b) := rfl
theorem p2104 : (c706 a b) * TCGen.eval a b TCGen.A = (c705 a b) := tc_inv a b (p2103 a b)
theorem p2105 : (c706 a b) * TCGen.eval a b TCGen.b = (c707 a b) := rfl
theorem p2106 : (c707 a b) * TCGen.eval a b TCGen.B = (c706 a b) := tc_inv a b (p2105 a b)
theorem p2107 : (c707 a b) * TCGen.eval a b TCGen.a = (c708 a b) := rfl
theorem p2108 : (c708 a b) * TCGen.eval a b TCGen.A = (c707 a b) := tc_inv a b (p2107 a b)
theorem p2109 : (c708 a b) * TCGen.eval a b TCGen.B = (c709 a b) := rfl
theorem p2110 : (c709 a b) * TCGen.eval a b TCGen.b = (c708 a b) := tc_inv a b (p2109 a b)
theorem p2111 : (c709 a b) * TCGen.eval a b TCGen.a = (c645 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p372 a b)) (p1735 a b)) (p2093 a b)) (p2095 a b)) (p2097 a b)) (p2099 a b)) (p2101 a b)) (p2103 a b)) (p2105 a b)) (p2107 a b)) (p2109 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p20 a b)) (p1746 a b)) (p1934 a b)) rfl
theorem p2112 : (c645 a b) * TCGen.eval a b TCGen.A = (c709 a b) := tc_inv a b (p2111 a b)
theorem p2113 : (c693 a b) * TCGen.eval a b TCGen.a = (c710 a b) := rfl
theorem p2114 : (c710 a b) * TCGen.eval a b TCGen.A = (c693 a b) := tc_inv a b (p2113 a b)
theorem p2115 : (c710 a b) * TCGen.eval a b TCGen.b = (c711 a b) := rfl
theorem p2116 : (c711 a b) * TCGen.eval a b TCGen.B = (c710 a b) := tc_inv a b (p2115 a b)
theorem p2117 : (c711 a b) * TCGen.eval a b TCGen.A = (c712 a b) := rfl
theorem p2118 : (c712 a b) * TCGen.eval a b TCGen.a = (c711 a b) := tc_inv a b (p2117 a b)
theorem p2119 : (c712 a b) * TCGen.eval a b TCGen.b = (c713 a b) := rfl
theorem p2120 : (c713 a b) * TCGen.eval a b TCGen.B = (c712 a b) := tc_inv a b (p2119 a b)
theorem p2121 : (c713 a b) * TCGen.eval a b TCGen.a = (c714 a b) := rfl
theorem p2122 : (c714 a b) * TCGen.eval a b TCGen.A = (c713 a b) := tc_inv a b (p2121 a b)
theorem p2123 : (c714 a b) * TCGen.eval a b TCGen.b = (c715 a b) := rfl
theorem p2124 : (c715 a b) * TCGen.eval a b TCGen.B = (c714 a b) := tc_inv a b (p2123 a b)
theorem p2125 : (c715 a b) * TCGen.eval a b TCGen.A = (c716 a b) := rfl
theorem p2126 : (c716 a b) * TCGen.eval a b TCGen.a = (c715 a b) := tc_inv a b (p2125 a b)
theorem p2127 : (c716 a b) * TCGen.eval a b TCGen.b = (c717 a b) := rfl
theorem p2128 : (c717 a b) * TCGen.eval a b TCGen.B = (c716 a b) := tc_inv a b (p2127 a b)
theorem p2129 : (c717 a b) * TCGen.eval a b TCGen.a = (c590 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p372 a b)) (p370 a b)) (p2076 a b)) (p2113 a b)) (p2115 a b)) (p2117 a b)) (p2119 a b)) (p2121 a b)) (p2123 a b)) (p2125 a b)) (p2127 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p247 a b)) (p249 a b)) (p1747 a b)) rfl
theorem p2130 : (c590 a b) * TCGen.eval a b TCGen.A = (c717 a b) := tc_inv a b (p2129 a b)
theorem p2131 : (c147 a b) * TCGen.eval a b TCGen.B = (c718 a b) := rfl
theorem p2132 : (c718 a b) * TCGen.eval a b TCGen.b = (c147 a b) := tc_inv a b (p2131 a b)
theorem p2133 : (c718 a b) * TCGen.eval a b TCGen.a = (c719 a b) := rfl
theorem p2134 : (c719 a b) * TCGen.eval a b TCGen.A = (c718 a b) := tc_inv a b (p2133 a b)
theorem p2135 : (c719 a b) * TCGen.eval a b TCGen.b = (c720 a b) := rfl
theorem p2136 : (c720 a b) * TCGen.eval a b TCGen.B = (c719 a b) := tc_inv a b (p2135 a b)
theorem p2137 : (c720 a b) * TCGen.eval a b TCGen.A = (c721 a b) := rfl
theorem p2138 : (c721 a b) * TCGen.eval a b TCGen.a = (c720 a b) := tc_inv a b (p2137 a b)
theorem p2139 : (c721 a b) * TCGen.eval a b TCGen.B = (c722 a b) := rfl
theorem p2141 : (c722 a b) * TCGen.eval a b TCGen.a = (c723 a b) := rfl
theorem p2143 : (c723 a b) * TCGen.eval a b TCGen.b = (c724 a b) := rfl
theorem p2144 : (c724 a b) * TCGen.eval a b TCGen.B = (c723 a b) := tc_inv a b (p2143 a b)
theorem p2145 : (c724 a b) * TCGen.eval a b TCGen.A = (c415 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p372 a b)) (p370 a b)) (p2131 a b)) (p2133 a b)) (p2135 a b)) (p2137 a b)) (p2139 a b)) (p2141 a b)) (p2143 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p20 a b)) (p22 a b)) (p1790 a b)) (p1796 a b)) (p1798 a b)) rfl
theorem p2146 : (c415 a b) * TCGen.eval a b TCGen.a = (c724 a b) := tc_inv a b (p2145 a b)
theorem p2147 : (c592 a b) * TCGen.eval a b TCGen.b = (c725 a b) := rfl
theorem p2148 : (c725 a b) * TCGen.eval a b TCGen.B = (c592 a b) := tc_inv a b (p2147 a b)
theorem p2149 : (c725 a b) * TCGen.eval a b TCGen.b = (c726 a b) := rfl
theorem p2150 : (c726 a b) * TCGen.eval a b TCGen.B = (c725 a b) := tc_inv a b (p2149 a b)
theorem p2151 : (c726 a b) * TCGen.eval a b TCGen.b = (c727 a b) := rfl
theorem p2152 : (c727 a b) * TCGen.eval a b TCGen.B = (c726 a b) := tc_inv a b (p2151 a b)
theorem p2153 : (c727 a b) * TCGen.eval a b TCGen.a = (c728 a b) := rfl
theorem p2154 : (c728 a b) * TCGen.eval a b TCGen.A = (c727 a b) := tc_inv a b (p2153 a b)
theorem p2155 : (c728 a b) * TCGen.eval a b TCGen.b = (c729 a b) := rfl
theorem p2156 : (c729 a b) * TCGen.eval a b TCGen.B = (c728 a b) := tc_inv a b (p2155 a b)
theorem p2157 : (c729 a b) * TCGen.eval a b TCGen.b = (c645 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p372 a b)) (p1860 a b)) (p1995 a b)) (p1753 a b)) (p2147 a b)) (p2149 a b)) (p2151 a b)) (p2153 a b)) (p2155 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p247 a b)) (p323 a b)) (p1779 a b)) (p1746 a b)) (p1934 a b)) rfl
theorem p2158 : (c645 a b) * TCGen.eval a b TCGen.B = (c729 a b) := tc_inv a b (p2157 a b)
theorem p2159 : (c701 a b) * TCGen.eval a b TCGen.B = (c730 a b) := rfl
theorem p2160 : (c730 a b) * TCGen.eval a b TCGen.b = (c701 a b) := tc_inv a b (p2159 a b)
theorem p2161 : (c730 a b) * TCGen.eval a b TCGen.B = (c731 a b) := rfl
theorem p2162 : (c731 a b) * TCGen.eval a b TCGen.b = (c730 a b) := tc_inv a b (p2161 a b)
theorem p2163 : (c731 a b) * TCGen.eval a b TCGen.a = (c732 a b) := rfl
theorem p2164 : (c732 a b) * TCGen.eval a b TCGen.A = (c731 a b) := tc_inv a b (p2163 a b)
theorem p2165 : (c732 a b) * TCGen.eval a b TCGen.B = (c733 a b) := rfl
theorem p2166 : (c733 a b) * TCGen.eval a b TCGen.b = (c732 a b) := tc_inv a b (p2165 a b)
theorem p2167 : (c733 a b) * TCGen.eval a b TCGen.B = (c225 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p1729 a b)) (p1751 a b)) (p1996 a b)) (p1861 a b)) (p1735 a b)) (p2093 a b)) (p2159 a b)) (p2161 a b)) (p2163 a b)) (p2165 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c8 a b)) (p20 a b)) (p1778 a b)) (p324 a b)) (p581 a b)) (p579 a b)) rfl
theorem p2168 : (c225 a b) * TCGen.eval a b TCGen.b = (c733 a b) := tc_inv a b (p2167 a b)
theorem p2169 : (c610 a b) * TCGen.eval a b TCGen.a = (c734 a b) := rfl
theorem p2170 : (c734 a b) * TCGen.eval a b TCGen.A = (c610 a b) := tc_inv a b (p2169 a b)
theorem p2172 : (c621 a b) * TCGen.eval a b TCGen.B = (c735 a b) := rfl
theorem p2173 : (c735 a b) * TCGen.eval a b TCGen.b = (c621 a b) := tc_inv a b (p2172 a b)
theorem p2175 : (c610 a b) * TCGen.eval a b TCGen.B = (c736 a b) := rfl
theorem p2176 : (c736 a b) * TCGen.eval a b TCGen.b = (c610 a b) := tc_inv a b (p2175 a b)
theorem p2178 : (c608 a b) * TCGen.eval a b TCGen.b = (c737 a b) := rfl
theorem p2179 : (c737 a b) * TCGen.eval a b TCGen.B = (c608 a b) := tc_inv a b (p2178 a b)
theorem p2181 : (c623 a b) * TCGen.eval a b TCGen.b = (c738 a b) := rfl
theorem p2182 : (c738 a b) * TCGen.eval a b TCGen.B = (c623 a b) := tc_inv a b (p2181 a b)
theorem p2184 : (c632 a b) * TCGen.eval a b TCGen.B = (c739 a b) := rfl
theorem p2185 : (c739 a b) * TCGen.eval a b TCGen.b = (c632 a b) := tc_inv a b (p2184 a b)
theorem p2186 : (c739 a b) * TCGen.eval a b TCGen.a = (c673 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p1790 a b)) (p1904 a b)) (p2184 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p1778 a b)) (p1768 a b)) (p2020 a b)) rfl
theorem p2187 : (c673 a b) * TCGen.eval a b TCGen.A = (c739 a b) := tc_inv a b (p2186 a b)
theorem p2188 : (c665 a b) * TCGen.eval a b TCGen.a = (c740 a b) := rfl
theorem p2189 : (c740 a b) * TCGen.eval a b TCGen.A = (c665 a b) := tc_inv a b (p2188 a b)
theorem p2190 : (c740 a b) * TCGen.eval a b TCGen.a = (c741 a b) := rfl
theorem p2191 : (c741 a b) * TCGen.eval a b TCGen.A = (c740 a b) := tc_inv a b (p2190 a b)
theorem p2192 : (c741 a b) * TCGen.eval a b TCGen.b = (c742 a b) := rfl
theorem p2193 : (c742 a b) * TCGen.eval a b TCGen.B = (c741 a b) := tc_inv a b (p2192 a b)
theorem p2194 : (c742 a b) * TCGen.eval a b TCGen.a = (c209 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p342 a b)) (p1985 a b)) (p2188 a b)) (p2190 a b)) (p2192 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p21 a b)) (p19 a b)) (p72 a b)) (p289 a b)) (p543 a b)) rfl
theorem p2195 : (c209 a b) * TCGen.eval a b TCGen.A = (c742 a b) := tc_inv a b (p2194 a b)
theorem p2196 : (c138 a b) * TCGen.eval a b TCGen.B = (c743 a b) := rfl
theorem p2197 : (c743 a b) * TCGen.eval a b TCGen.b = (c138 a b) := tc_inv a b (p2196 a b)
theorem p2198 : (c743 a b) * TCGen.eval a b TCGen.a = (c744 a b) := rfl
theorem p2199 : (c744 a b) * TCGen.eval a b TCGen.A = (c743 a b) := tc_inv a b (p2198 a b)
theorem p2200 : (c744 a b) * TCGen.eval a b TCGen.a = (c745 a b) := rfl
theorem p2201 : (c745 a b) * TCGen.eval a b TCGen.A = (c744 a b) := tc_inv a b (p2200 a b)
theorem p2202 : (c745 a b) * TCGen.eval a b TCGen.B = (c746 a b) := rfl
theorem p2203 : (c746 a b) * TCGen.eval a b TCGen.b = (c745 a b) := tc_inv a b (p2202 a b)
theorem p2204 : (c746 a b) * TCGen.eval a b TCGen.a = (c747 a b) := rfl
theorem p2205 : (c747 a b) * TCGen.eval a b TCGen.A = (c746 a b) := tc_inv a b (p2204 a b)
theorem p2206 : (c747 a b) * TCGen.eval a b TCGen.a = (c700 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p342 a b)) (p2196 a b)) (p2198 a b)) (p2200 a b)) (p2202 a b)) (p2204 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p1778 a b)) (p1768 a b)) (p2068 a b)) (p2092 a b)) rfl
theorem p2207 : (c700 a b) * TCGen.eval a b TCGen.A = (c747 a b) := tc_inv a b (p2206 a b)
theorem p2208 : (c535 a b) * TCGen.eval a b TCGen.b = (c748 a b) := rfl
theorem p2209 : (c748 a b) * TCGen.eval a b TCGen.B = (c535 a b) := tc_inv a b (p2208 a b)
theorem p2210 : (c748 a b) * TCGen.eval a b TCGen.b = (c749 a b) := rfl
theorem p2211 : (c749 a b) * TCGen.eval a b TCGen.B = (c748 a b) := tc_inv a b (p2210 a b)
theorem p2212 : (c749 a b) * TCGen.eval a b TCGen.a = (c736 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p24 a b)) (p334 a b)) (p1491 a b)) (p2208 a b)) (p2210 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p21 a b)) (p247 a b)) (p581 a b)) (p1858 a b)) (p2175 a b)) rfl
theorem p2213 : (c736 a b) * TCGen.eval a b TCGen.A = (c749 a b) := tc_inv a b (p2212 a b)
theorem p2214 : (c535 a b) * TCGen.eval a b TCGen.B = (c750 a b) := rfl
theorem p2215 : (c750 a b) * TCGen.eval a b TCGen.b = (c535 a b) := tc_inv a b (p2214 a b)
theorem p2216 : (c750 a b) * TCGen.eval a b TCGen.B = (c751 a b) := rfl
theorem p2217 : (c751 a b) * TCGen.eval a b TCGen.b = (c750 a b) := tc_inv a b (p2216 a b)
theorem p2218 : (c751 a b) * TCGen.eval a b TCGen.a = (c733 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p1790 a b)) (p331 a b)) (p1491 a b)) (p2214 a b)) (p2216 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p1778 a b)) (p324 a b)) (p581 a b)) (p579 a b)) (p2168 a b)) rfl
theorem p2220 : (c640 a b) * TCGen.eval a b TCGen.a = (c752 a b) := rfl
theorem p2221 : (c752 a b) * TCGen.eval a b TCGen.A = (c640 a b) := tc_inv a b (p2220 a b)
theorem p2222 : (c752 a b) * TCGen.eval a b TCGen.a = (c753 a b) := rfl
theorem p2223 : (c753 a b) * TCGen.eval a b TCGen.A = (c752 a b) := tc_inv a b (p2222 a b)
theorem p2224 : (c753 a b) * TCGen.eval a b TCGen.b = (c754 a b) := rfl
theorem p2225 : (c754 a b) * TCGen.eval a b TCGen.B = (c753 a b) := tc_inv a b (p2224 a b)
theorem p2226 : (c754 a b) * TCGen.eval a b TCGen.a = (c682 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p342 a b)) (p1534 a b)) (p1885 a b)) (p1922 a b)) (p2220 a b)) (p2222 a b)) (p2224 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p21 a b)) (p19 a b)) (p72 a b)) (p224 a b)) (p1751 a b)) (p1876 a b)) (p2046 a b)) rfl
theorem p2227 : (c682 a b) * TCGen.eval a b TCGen.A = (c754 a b) := tc_inv a b (p2226 a b)
theorem p2228 : (c646 a b) * TCGen.eval a b TCGen.a = (c755 a b) := rfl
theorem p2229 : (c755 a b) * TCGen.eval a b TCGen.A = (c646 a b) := tc_inv a b (p2228 a b)
theorem p2230 : (c755 a b) * TCGen.eval a b TCGen.a = (c756 a b) := rfl
theorem p2231 : (c756 a b) * TCGen.eval a b TCGen.A = (c755 a b) := tc_inv a b (p2230 a b)
theorem p2232 : (c756 a b) * TCGen.eval a b TCGen.B = (c757 a b) := rfl
theorem p2234 : (c757 a b) * TCGen.eval a b TCGen.a = (c758 a b) := rfl
theorem p2235 : (c758 a b) * TCGen.eval a b TCGen.A = (c757 a b) := tc_inv a b (p2234 a b)
theorem p2236 : (c758 a b) * TCGen.eval a b TCGen.a = (c759 a b) := rfl
theorem p2237 : (c759 a b) * TCGen.eval a b TCGen.A = (c758 a b) := tc_inv a b (p2236 a b)
theorem p2238 : (c759 a b) * TCGen.eval a b TCGen.a = (c760 a b) := rfl
theorem p2239 : (c760 a b) * TCGen.eval a b TCGen.A = (c759 a b) := tc_inv a b (p2238 a b)
theorem p2240 : (c760 a b) * TCGen.eval a b TCGen.B = (c761 a b) := rfl
theorem p2241 : (c761 a b) * TCGen.eval a b TCGen.b = (c760 a b) := tc_inv a b (p2240 a b)
theorem p2242 : (c761 a b) * TCGen.eval a b TCGen.a = (c690 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p342 a b)) (p1534 a b)) (p1934 a b)) (p1936 a b)) (p2228 a b)) (p2230 a b)) (p2232 a b)) (p2234 a b)) (p2236 a b)) (p2238 a b)) (p2240 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p1778 a b)) (p1768 a b)) (p2068 a b)) rfl
theorem p2243 : (c690 a b) * TCGen.eval a b TCGen.A = (c761 a b) := tc_inv a b (p2242 a b)
theorem p2244 : (c740 a b) * TCGen.eval a b TCGen.b = (c762 a b) := rfl
theorem p2245 : (c762 a b) * TCGen.eval a b TCGen.B = (c740 a b) := tc_inv a b (p2244 a b)
theorem p2246 : (c762 a b) * TCGen.eval a b TCGen.A = (c763 a b) := rfl
theorem p2247 : (c763 a b) * TCGen.eval a b TCGen.a = (c762 a b) := tc_inv a b (p2246 a b)
theorem p2248 : (c762 a b) * TCGen.eval a b TCGen.a = (c764 a b) := rfl
theorem p2249 : (c764 a b) * TCGen.eval a b TCGen.A = (c762 a b) := tc_inv a b (p2248 a b)
theorem p2250 : (c764 a b) * TCGen.eval a b TCGen.b = (c765 a b) := rfl
theorem p2251 : (c765 a b) * TCGen.eval a b TCGen.B = (c764 a b) := tc_inv a b (p2250 a b)
theorem p2252 : (c765 a b) * TCGen.eval a b TCGen.A = (c766 a b) := rfl
theorem p2253 : (c766 a b) * TCGen.eval a b TCGen.a = (c765 a b) := tc_inv a b (p2252 a b)
theorem p2254 : (c766 a b) * TCGen.eval a b TCGen.a = (c414 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p342 a b)) (p1985 a b)) (p1983 a b)) (p1982 a b)) (p2188 a b)) (p2244 a b)) (p2246 a b)) (p2247 a b)) (p2248 a b)) (p2250 a b)) (p2252 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p1790 a b)) (p1796 a b)) rfl
theorem p2255 : (c765 a b) = (c414 a b) := tc_col a b rfl (p2253 a b) (p2254 a b)
theorem p2256 : (c414 a b) = (c765 a b) := tc_sym (p2255 a b)
theorem p2257 : (c765 a b) = (c414 a b) := tc_sym (p2256 a b)
theorem p2258 : (c414 a b) = (c765 a b) := tc_sym (p2257 a b)
theorem p2259 : (c414 a b) * TCGen.eval a b TCGen.A = (c766 a b) := tc_cong a b (p2258 a b) (p2252 a b) rfl
theorem p2260 : (c766 a b) * TCGen.eval a b TCGen.a = (c414 a b) := tc_inv a b (p2259 a b)
theorem p2261 : (c414 a b) = (c765 a b) := tc_sym (p2257 a b)
theorem p2262 : (c413 a b) = (c764 a b) := tc_col a b (p2261 a b) (p1137 a b) (p2251 a b)
theorem p2263 : (c764 a b) = (c413 a b) := tc_sym (p2262 a b)
theorem p2264 : (c413 a b) = (c764 a b) := tc_sym (p2263 a b)
theorem p2265 : (c413 a b) * TCGen.eval a b TCGen.A = (c762 a b) := tc_cong a b (p2264 a b) (p2249 a b) rfl
theorem p2266 : (c762 a b) * TCGen.eval a b TCGen.a = (c413 a b) := tc_inv a b (p2265 a b)
theorem p2267 : (c665 a b) * TCGen.eval a b TCGen.b = (c767 a b) := rfl
theorem p2268 : (c767 a b) * TCGen.eval a b TCGen.B = (c665 a b) := tc_inv a b (p2267 a b)
theorem p2269 : (c767 a b) * TCGen.eval a b TCGen.a = (c768 a b) := rfl
theorem p2270 : (c768 a b) * TCGen.eval a b TCGen.A = (c767 a b) := tc_inv a b (p2269 a b)
theorem p2271 : (c768 a b) * TCGen.eval a b TCGen.a = (c769 a b) := rfl
theorem p2272 : (c769 a b) * TCGen.eval a b TCGen.A = (c768 a b) := tc_inv a b (p2271 a b)
theorem p2273 : (c769 a b) * TCGen.eval a b TCGen.b = (c770 a b) := rfl
theorem p2274 : (c770 a b) * TCGen.eval a b TCGen.B = (c769 a b) := tc_inv a b (p2273 a b)
theorem p2275 : (c770 a b) * TCGen.eval a b TCGen.b = (c771 a b) := rfl
theorem p2276 : (c771 a b) * TCGen.eval a b TCGen.B = (c770 a b) := tc_inv a b (p2275 a b)
theorem p2277 : (c771 a b) * TCGen.eval a b TCGen.a = (c772 a b) := rfl
theorem p2278 : (c772 a b) * TCGen.eval a b TCGen.A = (c771 a b) := tc_inv a b (p2277 a b)
theorem p2279 : (c772 a b) * TCGen.eval a b TCGen.a = (c773 a b) := rfl
theorem p2280 : (c773 a b) * TCGen.eval a b TCGen.A = (c772 a b) := tc_inv a b (p2279 a b)
theorem p2281 : (c773 a b) * TCGen.eval a b TCGen.b = (c662 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p342 a b)) (p1985 a b)) (p2267 a b)) (p2269 a b)) (p2271 a b)) (p2273 a b)) (p2275 a b)) (p2277 a b)) (p2279 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p21 a b)) (p247 a b)) (p581 a b)) (p1855 a b)) (p1977 a b)) rfl
theorem p2282 : (c662 a b) * TCGen.eval a b TCGen.B = (c773 a b) := tc_inv a b (p2281 a b)
theorem p2283 : (c743 a b) * TCGen.eval a b TCGen.A = (c774 a b) := rfl
theorem p2284 : (c774 a b) * TCGen.eval a b TCGen.a = (c743 a b) := tc_inv a b (p2283 a b)
theorem p2285 : (c744 a b) * TCGen.eval a b TCGen.B = (c485 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p342 a b)) (p2196 a b)) (p2283 a b)) (p2284 a b)) (p2198 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p24 a b)) (p55 a b)) (p1522 a b)) (p1521 a b)) (p1225 a b)) (p1354 a b)) (p1352 a b)) (p1351 a b)) rfl
theorem p2286 : (c485 a b) * TCGen.eval a b TCGen.b = (c744 a b) := tc_inv a b (p2285 a b)
theorem p2287 : (c743 a b) * TCGen.eval a b TCGen.B = (c775 a b) := rfl
theorem p2288 : (c775 a b) * TCGen.eval a b TCGen.b = (c743 a b) := tc_inv a b (p2287 a b)
theorem p2289 : (c775 a b) * TCGen.eval a b TCGen.a = (c776 a b) := rfl
theorem p2291 : (c776 a b) * TCGen.eval a b TCGen.a = (c777 a b) := rfl
theorem p2293 : (c777 a b) * TCGen.eval a b TCGen.B = (c778 a b) := rfl
theorem p2295 : (c778 a b) * TCGen.eval a b TCGen.B = (c779 a b) := rfl
theorem p2296 : (c779 a b) * TCGen.eval a b TCGen.b = (c778 a b) := tc_inv a b (p2295 a b)
theorem p2297 : (c779 a b) * TCGen.eval a b TCGen.a = (c780 a b) := rfl
theorem p2298 : (c780 a b) * TCGen.eval a b TCGen.A = (c779 a b) := tc_inv a b (p2297 a b)
theorem p2299 : (c780 a b) * TCGen.eval a b TCGen.a = (c781 a b) := rfl
theorem p2300 : (c781 a b) * TCGen.eval a b TCGen.A = (c780 a b) := tc_inv a b (p2299 a b)
theorem p2301 : (c781 a b) * TCGen.eval a b TCGen.B = (c782 a b) := rfl
theorem p2302 : (c782 a b) * TCGen.eval a b TCGen.b = (c781 a b) := tc_inv a b (p2301 a b)
theorem p2303 : (c782 a b) * TCGen.eval a b TCGen.B = (c612 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p342 a b)) (p2196 a b)) (p2287 a b)) (p2289 a b)) (p2291 a b)) (p2293 a b)) (p2295 a b)) (p2297 a b)) (p2299 a b)) (p2301 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p1778 a b)) (p324 a b)) (p581 a b)) (p1855 a b)) rfl
theorem p2304 : (c612 a b) * TCGen.eval a b TCGen.b = (c782 a b) := tc_inv a b (p2303 a b)
theorem p2305 : (c552 a b) * TCGen.eval a b TCGen.b = (c783 a b) := rfl
theorem p2306 : (c783 a b) * TCGen.eval a b TCGen.B = (c552 a b) := tc_inv a b (p2305 a b)
theorem p2307 : (c783 a b) * TCGen.eval a b TCGen.a = (c784 a b) := rfl
theorem p2308 : (c784 a b) * TCGen.eval a b TCGen.A = (c783 a b) := tc_inv a b (p2307 a b)
theorem p2309 : (c784 a b) * TCGen.eval a b TCGen.b = (c785 a b) := rfl
theorem p2310 : (c785 a b) * TCGen.eval a b TCGen.B = (c784 a b) := tc_inv a b (p2309 a b)
theorem p2311 : (c785 a b) * TCGen.eval a b TCGen.A = (c680 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p24 a b)) (p55 a b)) (p1225 a b)) (p1561 a b)) (p1613 a b)) (p1615 a b)) (p2305 a b)) (p2307 a b)) (p2309 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p21 a b)) (p1729 a b)) (p1751 a b)) (p1876 a b)) (p2049 a b)) rfl
theorem p2312 : (c680 a b) * TCGen.eval a b TCGen.a = (c785 a b) := tc_inv a b (p2311 a b)
theorem p2313 : (c246 a b) * TCGen.eval a b TCGen.b = (c786 a b) := rfl
theorem p2314 : (c786 a b) * TCGen.eval a b TCGen.B = (c246 a b) := tc_inv a b (p2313 a b)
theorem p2315 : (c786 a b) * TCGen.eval a b TCGen.A = (c787 a b) := rfl
theorem p2316 : (c787 a b) * TCGen.eval a b TCGen.a = (c786 a b) := tc_inv a b (p2315 a b)
theorem p2317 : (c787 a b) * TCGen.eval a b TCGen.B = (c788 a b) := rfl
theorem p2318 : (c788 a b) * TCGen.eval a b TCGen.b = (c787 a b) := tc_inv a b (p2317 a b)
theorem p2319 : (c788 a b) * TCGen.eval a b TCGen.a = (c789 a b) := rfl
theorem p2321 : (c789 a b) * TCGen.eval a b TCGen.b = (c790 a b) := rfl
theorem p2323 : (c790 a b) * TCGen.eval a b TCGen.A = (c791 a b) := rfl
theorem p2324 : (c791 a b) * TCGen.eval a b TCGen.a = (c790 a b) := tc_inv a b (p2323 a b)
theorem p2325 : (c791 a b) * TCGen.eval a b TCGen.B = (c792 a b) := rfl
theorem p2326 : (c792 a b) * TCGen.eval a b TCGen.b = (c791 a b) := tc_inv a b (p2325 a b)
theorem p2327 : (c792 a b) * TCGen.eval a b TCGen.a = (c599 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p24 a b)) (p55 a b)) (p53 a b)) (p1531 a b)) (p2313 a b)) (p2315 a b)) (p2317 a b)) (p2319 a b)) (p2321 a b)) (p2323 a b)) (p2325 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p1778 a b)) (p1810 a b)) (p1818 a b)) rfl
theorem p2328 : (c599 a b) * TCGen.eval a b TCGen.A = (c792 a b) := tc_inv a b (p2327 a b)
theorem p2329 : (c633 a b) * TCGen.eval a b TCGen.b = (c793 a b) := rfl
theorem p2330 : (c793 a b) * TCGen.eval a b TCGen.B = (c633 a b) := tc_inv a b (p2329 a b)
theorem p2331 : (c793 a b) * TCGen.eval a b TCGen.b = (c794 a b) := rfl
theorem p2332 : (c794 a b) * TCGen.eval a b TCGen.B = (c793 a b) := tc_inv a b (p2331 a b)
theorem p2333 : (c794 a b) * TCGen.eval a b TCGen.a = (c795 a b) := rfl
theorem p2334 : (c795 a b) * TCGen.eval a b TCGen.A = (c794 a b) := tc_inv a b (p2333 a b)
theorem p2335 : (c795 a b) * TCGen.eval a b TCGen.b = (c669 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p22 a b)) (p24 a b)) (p334 a b)) (p332 a b)) (p1904 a b)) (p1906 a b)) (p2329 a b)) (p2331 a b)) (p2333 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c9 a b)) (p21 a b)) (p247 a b)) (p323 a b)) (p1768 a b)) (p1436 a b)) (p2010 a b)) rfl
theorem p2336 : (c669 a b) * TCGen.eval a b TCGen.B = (c795 a b) := tc_inv a b (p2335 a b)
theorem p2337 : (c632 a b) * TCGen.eval a b TCGen.a = (c796 a b) := rfl
theorem p2338 : (c796 a b) * TCGen.eval a b TCGen.A = (c632 a b) := tc_inv a b (p2337 a b)
theorem p2339 : (c673 a b) * TCGen.eval a b TCGen.a = (c797 a b) := rfl
theorem p2340 : (c797 a b) * TCGen.eval a b TCGen.A = (c673 a b) := tc_inv a b (p2339 a b)
theorem p2342 : (c739 a b) * TCGen.eval a b TCGen.B = (c798 a b) := rfl
theorem p2343 : (c798 a b) * TCGen.eval a b TCGen.b = (c739 a b) := tc_inv a b (p2342 a b)
theorem p2345 : (c752 a b) * TCGen.eval a b TCGen.b = (c799 a b) := rfl
theorem p2347 : (c799 a b) * TCGen.eval a b TCGen.a = (c800 a b) := rfl
theorem p2348 : (c800 a b) * TCGen.eval a b TCGen.A = (c799 a b) := tc_inv a b (p2347 a b)
theorem p2349 : (c800 a b) * TCGen.eval a b TCGen.a = (c801 a b) := rfl
theorem p2350 : (c801 a b) * TCGen.eval a b TCGen.A = (c800 a b) := tc_inv a b (p2349 a b)
theorem p2351 : (c801 a b) * TCGen.eval a b TCGen.b = (c766 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p1534 a b)) (p1885 a b)) (p1922 a b)) (p2220 a b)) (p2345 a b)) (p2347 a b)) (p2349 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p1790 a b)) (p1796 a b)) (p2259 a b)) rfl
theorem p2352 : (c766 a b) * TCGen.eval a b TCGen.B = (c801 a b) := tc_inv a b (p2351 a b)
theorem p2353 : (c755 a b) * TCGen.eval a b TCGen.B = (c494 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p1534 a b)) (p1934 a b)) (p1936 a b)) (p2228 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p24 a b)) (p55 a b)) (p1522 a b)) (p1006 a b)) (p1537 a b)) (p1388 a b)) rfl
theorem p2354 : (c494 a b) * TCGen.eval a b TCGen.b = (c755 a b) := tc_inv a b (p2353 a b)
theorem p2355 : (c767 a b) * TCGen.eval a b TCGen.A = (c802 a b) := rfl
theorem p2356 : (c802 a b) * TCGen.eval a b TCGen.a = (c767 a b) := tc_inv a b (p2355 a b)
theorem p2357 : (c802 a b) * TCGen.eval a b TCGen.a = (c775 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p1985 a b)) (p1983 a b)) (p1982 a b)) (p2267 a b)) (p2355 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p2196 a b)) (p2283 a b)) (p2284 a b)) (p2287 a b)) rfl
theorem p2358 : (c767 a b) = (c775 a b) := tc_col a b rfl (p2356 a b) (p2357 a b)
theorem p2359 : (c775 a b) = (c767 a b) := tc_sym (p2358 a b)
theorem p2360 : (c767 a b) = (c775 a b) := tc_sym (p2359 a b)
theorem p2361 : (c768 a b) = (c776 a b) := tc_col a b (p2360 a b) (p2269 a b) (p2289 a b)
theorem p2362 : (c776 a b) = (c768 a b) := tc_sym (p2361 a b)
theorem p2363 : (c767 a b) = (c775 a b) := tc_sym (p2359 a b)
theorem p2364 : (c767 a b) * TCGen.eval a b TCGen.b = (c743 a b) := tc_cong a b (p2363 a b) (p2288 a b) rfl
theorem p2365 : (c743 a b) * TCGen.eval a b TCGen.B = (c767 a b) := tc_inv a b (p2364 a b)
theorem p2366 : (c768 a b) = (c776 a b) := tc_sym (p2362 a b)
theorem p2367 : (c769 a b) = (c777 a b) := tc_col a b (p2366 a b) (p2271 a b) (p2291 a b)
theorem p2368 : (c777 a b) = (c769 a b) := tc_sym (p2367 a b)
theorem p2369 : (c769 a b) = (c777 a b) := tc_sym (p2368 a b)
theorem p2370 : (c769 a b) * TCGen.eval a b TCGen.B = (c778 a b) := tc_cong a b (p2369 a b) (p2293 a b) rfl
theorem p2371 : (c778 a b) * TCGen.eval a b TCGen.b = (c769 a b) := tc_inv a b (p2370 a b)
theorem p2372 : (c768 a b) * TCGen.eval a b TCGen.b = (c803 a b) := rfl
theorem p2373 : (c803 a b) * TCGen.eval a b TCGen.B = (c768 a b) := tc_inv a b (p2372 a b)
theorem p2374 : (c803 a b) * TCGen.eval a b TCGen.b = (c804 a b) := rfl
theorem p2375 : (c804 a b) * TCGen.eval a b TCGen.B = (c803 a b) := tc_inv a b (p2374 a b)
theorem p2376 : (c804 a b) * TCGen.eval a b TCGen.a = (c527 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p1985 a b)) (p2267 a b)) (p2269 a b)) (p2372 a b)) (p2374 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p1790 a b)) (p331 a b)) (p1336 a b)) (p1809 a b)) (p1474 a b)) rfl
theorem p2377 : (c527 a b) * TCGen.eval a b TCGen.A = (c804 a b) := tc_inv a b (p2376 a b)
theorem p2378 : (c768 a b) * TCGen.eval a b TCGen.B = (c805 a b) := rfl
theorem p2379 : (c805 a b) * TCGen.eval a b TCGen.b = (c768 a b) := tc_inv a b (p2378 a b)
theorem p2380 : (c805 a b) * TCGen.eval a b TCGen.B = (c804 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p2196 a b)) (p2365 a b)) (p2269 a b)) (p2378 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p24 a b)) (p334 a b)) (p1336 a b)) (p1334 a b)) (p1471 a b)) (p2377 a b)) rfl
theorem p2381 : (c804 a b) * TCGen.eval a b TCGen.b = (c805 a b) := tc_inv a b (p2380 a b)
theorem p2382 : (c596 a b) * TCGen.eval a b TCGen.a = (c806 a b) := rfl
theorem p2383 : (c806 a b) * TCGen.eval a b TCGen.A = (c596 a b) := tc_inv a b (p2382 a b)
theorem p2384 : (c806 a b) * TCGen.eval a b TCGen.a = (c807 a b) := rfl
theorem p2386 : (c807 a b) * TCGen.eval a b TCGen.b = (c808 a b) := rfl
theorem p2388 : (c808 a b) * TCGen.eval a b TCGen.a = (c809 a b) := rfl
theorem p2390 : (c809 a b) * TCGen.eval a b TCGen.a = (c810 a b) := rfl
theorem p2392 : (c810 a b) * TCGen.eval a b TCGen.a = (c811 a b) := rfl
theorem p2393 : (c811 a b) * TCGen.eval a b TCGen.A = (c810 a b) := tc_inv a b (p2392 a b)
theorem p2394 : (c811 a b) * TCGen.eval a b TCGen.b = (c812 a b) := rfl
theorem p2395 : (c812 a b) * TCGen.eval a b TCGen.B = (c811 a b) := tc_inv a b (p2394 a b)
theorem p2396 : (c812 a b) * TCGen.eval a b TCGen.a = (c766 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p1534 a b)) (p1745 a b)) (p1778 a b)) (p1810 a b)) (p2382 a b)) (p2384 a b)) (p2386 a b)) (p2388 a b)) (p2390 a b)) (p2392 a b)) (p2394 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p1790 a b)) (p1796 a b)) (p2259 a b)) rfl
theorem p2397 : (c766 a b) * TCGen.eval a b TCGen.A = (c812 a b) := tc_inv a b (p2396 a b)
theorem p2398 : (c641 a b) * TCGen.eval a b TCGen.a = (c813 a b) := rfl
theorem p2399 : (c813 a b) * TCGen.eval a b TCGen.A = (c641 a b) := tc_inv a b (p2398 a b)
theorem p2400 : (c813 a b) * TCGen.eval a b TCGen.b = (c814 a b) := rfl
theorem p2401 : (c814 a b) * TCGen.eval a b TCGen.B = (c813 a b) := tc_inv a b (p2400 a b)
theorem p2402 : (c814 a b) * TCGen.eval a b TCGen.A = (c815 a b) := rfl
theorem p2403 : (c815 a b) * TCGen.eval a b TCGen.a = (c814 a b) := tc_inv a b (p2402 a b)
theorem p2404 : (c815 a b) * TCGen.eval a b TCGen.a = (c774 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p1534 a b)) (p1885 a b)) (p1883 a b)) (p1882 a b)) (p1922 a b)) (p1924 a b)) (p1926 a b)) (p1927 a b)) (p2398 a b)) (p2400 a b)) (p2402 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p2196 a b)) (p2283 a b)) rfl
theorem p2405 : (c814 a b) = (c774 a b) := tc_col a b rfl (p2403 a b) (p2404 a b)
theorem p2406 : (c774 a b) = (c814 a b) := tc_sym (p2405 a b)
theorem p2407 : (c814 a b) = (c774 a b) := tc_sym (p2406 a b)
theorem p2408 : (c774 a b) = (c814 a b) := tc_sym (p2407 a b)
theorem p2409 : (c774 a b) * TCGen.eval a b TCGen.A = (c815 a b) := tc_cong a b (p2408 a b) (p2402 a b) rfl
theorem p2410 : (c815 a b) * TCGen.eval a b TCGen.a = (c774 a b) := tc_inv a b (p2409 a b)
theorem p2411 : (c774 a b) = (c814 a b) := tc_sym (p2407 a b)
theorem p2412 : (c774 a b) * TCGen.eval a b TCGen.B = (c813 a b) := tc_cong a b (p2411 a b) (p2401 a b) rfl
theorem p2413 : (c813 a b) * TCGen.eval a b TCGen.b = (c774 a b) := tc_inv a b (p2412 a b)
theorem p2414 : (c738 a b) * TCGen.eval a b TCGen.a = (c816 a b) := rfl
theorem p2416 : (c816 a b) * TCGen.eval a b TCGen.a = (c817 a b) := rfl
theorem p2417 : (c817 a b) * TCGen.eval a b TCGen.A = (c816 a b) := tc_inv a b (p2416 a b)
theorem p2418 : (c817 a b) * TCGen.eval a b TCGen.b = (c818 a b) := rfl
theorem p2419 : (c818 a b) * TCGen.eval a b TCGen.B = (c817 a b) := tc_inv a b (p2418 a b)
theorem p2420 : (c818 a b) * TCGen.eval a b TCGen.b = (c819 a b) := rfl
theorem p2421 : (c819 a b) * TCGen.eval a b TCGen.B = (c818 a b) := tc_inv a b (p2420 a b)
theorem p2422 : (c819 a b) * TCGen.eval a b TCGen.a = (c820 a b) := rfl
theorem p2423 : (c820 a b) * TCGen.eval a b TCGen.A = (c819 a b) := tc_inv a b (p2422 a b)
theorem p2424 : (c820 a b) * TCGen.eval a b TCGen.a = (c821 a b) := rfl
theorem p2425 : (c821 a b) * TCGen.eval a b TCGen.A = (c820 a b) := tc_inv a b (p2424 a b)
theorem p2426 : (c821 a b) * TCGen.eval a b TCGen.b = (c822 a b) := rfl
theorem p2427 : (c822 a b) * TCGen.eval a b TCGen.B = (c821 a b) := tc_inv a b (p2426 a b)
theorem p2428 : (c822 a b) * TCGen.eval a b TCGen.b = (c823 a b) := rfl
theorem p2429 : (c823 a b) * TCGen.eval a b TCGen.B = (c822 a b) := tc_inv a b (p2428 a b)
theorem p2430 : (c823 a b) * TCGen.eval a b TCGen.a = (c478 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p1534 a b)) (p1885 a b)) (p2181 a b)) (p2414 a b)) (p2416 a b)) (p2418 a b)) (p2420 a b)) (p2422 a b)) (p2424 a b)) (p2426 a b)) (p2428 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p1790 a b)) (p331 a b)) (p1336 a b)) rfl
theorem p2431 : (c478 a b) * TCGen.eval a b TCGen.A = (c823 a b) := tc_inv a b (p2430 a b)
theorem p2432 : (c646 a b) * TCGen.eval a b TCGen.B = (c824 a b) := rfl
theorem p2433 : (c824 a b) * TCGen.eval a b TCGen.b = (c646 a b) := tc_inv a b (p2432 a b)
theorem p2434 : (c824 a b) * TCGen.eval a b TCGen.A = (c825 a b) := rfl
theorem p2435 : (c825 a b) * TCGen.eval a b TCGen.a = (c824 a b) := tc_inv a b (p2434 a b)
theorem p2436 : (c824 a b) * TCGen.eval a b TCGen.a = (c826 a b) := rfl
theorem p2437 : (c826 a b) * TCGen.eval a b TCGen.A = (c824 a b) := tc_inv a b (p2436 a b)
theorem p2438 : (c826 a b) * TCGen.eval a b TCGen.B = (c664 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p1534 a b)) (p1934 a b)) (p2112 a b)) (p2111 a b)) (p1936 a b)) (p2432 a b)) (p2434 a b)) (p2435 a b)) (p2436 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p1985 a b)) (p1983 a b)) (p1981 a b)) (p1980 a b)) rfl
theorem p2439 : (c664 a b) * TCGen.eval a b TCGen.b = (c826 a b) := tc_inv a b (p2438 a b)
theorem p2440 : (c729 a b) * TCGen.eval a b TCGen.a = (c827 a b) := rfl
theorem p2441 : (c827 a b) * TCGen.eval a b TCGen.A = (c729 a b) := tc_inv a b (p2440 a b)
theorem p2442 : (c827 a b) * TCGen.eval a b TCGen.a = (c828 a b) := rfl
theorem p2444 : (c828 a b) * TCGen.eval a b TCGen.B = (c829 a b) := rfl
theorem p2446 : (c829 a b) * TCGen.eval a b TCGen.B = (c830 a b) := rfl
theorem p2447 : (c830 a b) * TCGen.eval a b TCGen.b = (c829 a b) := tc_inv a b (p2446 a b)
theorem p2448 : (c830 a b) * TCGen.eval a b TCGen.a = (c831 a b) := rfl
theorem p2449 : (c831 a b) * TCGen.eval a b TCGen.A = (c830 a b) := tc_inv a b (p2448 a b)
theorem p2450 : (c831 a b) * TCGen.eval a b TCGen.a = (c832 a b) := rfl
theorem p2451 : (c832 a b) * TCGen.eval a b TCGen.A = (c831 a b) := tc_inv a b (p2450 a b)
theorem p2452 : (c832 a b) * TCGen.eval a b TCGen.B = (c833 a b) := rfl
theorem p2453 : (c833 a b) * TCGen.eval a b TCGen.b = (c832 a b) := tc_inv a b (p2452 a b)
theorem p2454 : (c833 a b) * TCGen.eval a b TCGen.B = (c823 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p1534 a b)) (p1934 a b)) (p2158 a b)) (p2440 a b)) (p2442 a b)) (p2444 a b)) (p2446 a b)) (p2448 a b)) (p2450 a b)) (p2452 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p24 a b)) (p334 a b)) (p1336 a b)) (p2431 a b)) rfl
theorem p2455 : (c823 a b) * TCGen.eval a b TCGen.b = (c833 a b) := tc_inv a b (p2454 a b)
theorem p2456 : (c740 a b) * TCGen.eval a b TCGen.B = (c834 a b) := rfl
theorem p2457 : (c834 a b) * TCGen.eval a b TCGen.b = (c740 a b) := tc_inv a b (p2456 a b)
theorem p2458 : (c834 a b) * TCGen.eval a b TCGen.a = (c835 a b) := rfl
theorem p2459 : (c835 a b) * TCGen.eval a b TCGen.A = (c834 a b) := tc_inv a b (p2458 a b)
theorem p2460 : (c835 a b) * TCGen.eval a b TCGen.b = (c836 a b) := rfl
theorem p2461 : (c836 a b) * TCGen.eval a b TCGen.B = (c835 a b) := tc_inv a b (p2460 a b)
theorem p2462 : (c836 a b) * TCGen.eval a b TCGen.a = (c837 a b) := rfl
theorem p2463 : (c837 a b) * TCGen.eval a b TCGen.A = (c836 a b) := tc_inv a b (p2462 a b)
theorem p2464 : (c837 a b) * TCGen.eval a b TCGen.B = (c838 a b) := rfl
theorem p2465 : (c838 a b) * TCGen.eval a b TCGen.b = (c837 a b) := tc_inv a b (p2464 a b)
theorem p2466 : (c838 a b) * TCGen.eval a b TCGen.a = (c839 a b) := rfl
theorem p2467 : (c839 a b) * TCGen.eval a b TCGen.A = (c838 a b) := tc_inv a b (p2466 a b)
theorem p2468 : (c839 a b) * TCGen.eval a b TCGen.b = (c840 a b) := rfl
theorem p2469 : (c840 a b) * TCGen.eval a b TCGen.B = (c839 a b) := tc_inv a b (p2468 a b)
theorem p2470 : (c840 a b) * TCGen.eval a b TCGen.a = (c841 a b) := rfl
theorem p2471 : (c841 a b) * TCGen.eval a b TCGen.A = (c840 a b) := tc_inv a b (p2470 a b)
theorem p2472 : (c841 a b) * TCGen.eval a b TCGen.B = (c21 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p1985 a b)) (p2188 a b)) (p2456 a b)) (p2458 a b)) (p2460 a b)) (p2462 a b)) (p2464 a b)) (p2466 a b)) (p2468 a b)) (p2470 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p24 a b)) (p55 a b)) (p53 a b)) (p51 a b)) rfl
theorem p2473 : (c21 a b) * TCGen.eval a b TCGen.b = (c841 a b) := tc_inv a b (p2472 a b)
theorem p2474 : (c826 a b) * TCGen.eval a b TCGen.a = (c842 a b) := rfl
theorem p2475 : (c842 a b) * TCGen.eval a b TCGen.A = (c826 a b) := tc_inv a b (p2474 a b)
theorem p2476 : (c842 a b) * TCGen.eval a b TCGen.b = (c843 a b) := rfl
theorem p2477 : (c843 a b) * TCGen.eval a b TCGen.B = (c842 a b) := tc_inv a b (p2476 a b)
theorem p2478 : (c843 a b) * TCGen.eval a b TCGen.A = (c844 a b) := rfl
theorem p2479 : (c844 a b) * TCGen.eval a b TCGen.a = (c843 a b) := tc_inv a b (p2478 a b)
theorem p2480 : (c844 a b) * TCGen.eval a b TCGen.b = (c845 a b) := rfl
theorem p2481 : (c845 a b) * TCGen.eval a b TCGen.B = (c844 a b) := tc_inv a b (p2480 a b)
theorem p2482 : (c845 a b) * TCGen.eval a b TCGen.a = (c846 a b) := rfl
theorem p2483 : (c846 a b) * TCGen.eval a b TCGen.A = (c845 a b) := tc_inv a b (p2482 a b)
theorem p2484 : (c846 a b) * TCGen.eval a b TCGen.b = (c847 a b) := rfl
theorem p2485 : (c847 a b) * TCGen.eval a b TCGen.B = (c846 a b) := tc_inv a b (p2484 a b)
theorem p2486 : (c847 a b) * TCGen.eval a b TCGen.A = (c848 a b) := rfl
theorem p2487 : (c848 a b) * TCGen.eval a b TCGen.a = (c847 a b) := tc_inv a b (p2486 a b)
theorem p2488 : (c848 a b) * TCGen.eval a b TCGen.b = (c849 a b) := rfl
theorem p2489 : (c849 a b) * TCGen.eval a b TCGen.B = (c848 a b) := tc_inv a b (p2488 a b)
theorem p2490 : (c849 a b) * TCGen.eval a b TCGen.a = (c739 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p1985 a b)) (p1983 a b)) (p2439 a b)) (p2474 a b)) (p2476 a b)) (p2478 a b)) (p2480 a b)) (p2482 a b)) (p2484 a b)) (p2486 a b)) (p2488 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p1790 a b)) (p1904 a b)) (p2184 a b)) rfl
theorem p2491 : (c739 a b) * TCGen.eval a b TCGen.A = (c849 a b) := tc_inv a b (p2490 a b)
theorem p2492 : (c664 a b) * TCGen.eval a b TCGen.B = (c850 a b) := rfl
theorem p2493 : (c850 a b) * TCGen.eval a b TCGen.b = (c664 a b) := tc_inv a b (p2492 a b)
theorem p2494 : (c850 a b) * TCGen.eval a b TCGen.a = (c851 a b) := rfl
theorem p2495 : (c851 a b) * TCGen.eval a b TCGen.A = (c850 a b) := tc_inv a b (p2494 a b)
theorem p2496 : (c851 a b) * TCGen.eval a b TCGen.b = (c852 a b) := rfl
theorem p2498 : (c852 a b) * TCGen.eval a b TCGen.A = (c853 a b) := rfl
theorem p2500 : (c853 a b) * TCGen.eval a b TCGen.B = (c854 a b) := rfl
theorem p2501 : (c854 a b) * TCGen.eval a b TCGen.b = (c853 a b) := tc_inv a b (p2500 a b)
theorem p2502 : (c854 a b) * TCGen.eval a b TCGen.a = (c855 a b) := rfl
theorem p2503 : (c855 a b) * TCGen.eval a b TCGen.A = (c854 a b) := tc_inv a b (p2502 a b)
theorem p2504 : (c855 a b) * TCGen.eval a b TCGen.b = (c474 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p1985 a b)) (p1983 a b)) (p2492 a b)) (p2494 a b)) (p2496 a b)) (p2498 a b)) (p2500 a b)) (p2502 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p24 a b)) (p26 a b)) (p13 a b)) (p105 a b)) (p115 a b)) (p1286 a b)) rfl
theorem p2505 : (c474 a b) * TCGen.eval a b TCGen.B = (c855 a b) := tc_inv a b (p2504 a b)
theorem p2506 : (c744 a b) * TCGen.eval a b TCGen.b = (c856 a b) := rfl
theorem p2507 : (c856 a b) * TCGen.eval a b TCGen.B = (c744 a b) := tc_inv a b (p2506 a b)
theorem p2508 : (c856 a b) * TCGen.eval a b TCGen.b = (c857 a b) := rfl
theorem p2509 : (c857 a b) * TCGen.eval a b TCGen.B = (c856 a b) := tc_inv a b (p2508 a b)
theorem p2510 : (c857 a b) * TCGen.eval a b TCGen.b = (c858 a b) := rfl
theorem p2511 : (c858 a b) * TCGen.eval a b TCGen.B = (c857 a b) := tc_inv a b (p2510 a b)
theorem p2512 : (c858 a b) * TCGen.eval a b TCGen.a = (c859 a b) := rfl
theorem p2513 : (c859 a b) * TCGen.eval a b TCGen.A = (c858 a b) := tc_inv a b (p2512 a b)
theorem p2514 : (c859 a b) * TCGen.eval a b TCGen.b = (c435 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p1985 a b)) (p2267 a b)) (p2364 a b)) (p2198 a b)) (p2506 a b)) (p2508 a b)) (p2510 a b)) (p2512 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p1790 a b)) (p331 a b)) (p333 a b)) (p55 a b)) (p53 a b)) (p1197 a b)) rfl
theorem p2515 : (c435 a b) * TCGen.eval a b TCGen.B = (c859 a b) := tc_inv a b (p2514 a b)
theorem p2516 : (c834 a b) * TCGen.eval a b TCGen.B = (c860 a b) := rfl
theorem p2517 : (c860 a b) * TCGen.eval a b TCGen.b = (c834 a b) := tc_inv a b (p2516 a b)
theorem p2518 : (c860 a b) * TCGen.eval a b TCGen.B = (c762 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p342 a b)) (p2196 a b)) (p2365 a b)) (p2268 a b)) (p2188 a b)) (p2456 a b)) (p2516 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c10 a b)) (p24 a b)) (p334 a b)) (p332 a b)) (p1796 a b)) (p1798 a b)) (p1141 a b)) (p1134 a b)) (p2265 a b)) rfl
theorem p2519 : (c762 a b) * TCGen.eval a b TCGen.b = (c860 a b) := tc_inv a b (p2518 a b)
theorem p2520 : (c413 a b) * TCGen.eval a b TCGen.a = (c861 a b) := rfl
theorem p2521 : (c861 a b) * TCGen.eval a b TCGen.A = (c413 a b) := tc_inv a b (p2520 a b)
theorem p2523 : (c485 a b) * TCGen.eval a b TCGen.B = (c862 a b) := rfl
theorem p2524 : (c862 a b) * TCGen.eval a b TCGen.b = (c485 a b) := tc_inv a b (p2523 a b)
theorem p2526 : (c589 a b) * TCGen.eval a b TCGen.b = (c863 a b) := rfl
theorem p2528 : (c863 a b) * TCGen.eval a b TCGen.a = (c709 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p26 a b)) (p120 a b)) (p1006 a b)) (p1557 a b)) (p1705 a b)) (p2526 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p25 a b)) (p23 a b)) (p1746 a b)) (p1934 a b)) (p2112 a b)) rfl
theorem p2530 : (c298 a b) * TCGen.eval a b TCGen.B = (c864 a b) := rfl
theorem p2532 : (c864 a b) * TCGen.eval a b TCGen.a = (c865 a b) := rfl
theorem p2533 : (c865 a b) * TCGen.eval a b TCGen.A = (c864 a b) := tc_inv a b (p2532 a b)
theorem p2534 : (c865 a b) * TCGen.eval a b TCGen.a = (c833 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p26 a b)) (p120 a b)) (p1547 a b)) (p1540 a b)) (p786 a b)) (p2530 a b)) (p2532 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p334 a b)) (p1336 a b)) (p2431 a b)) (p2455 a b)) rfl
theorem p2535 : (c833 a b) * TCGen.eval a b TCGen.A = (c865 a b) := tc_inv a b (p2534 a b)
theorem p2536 : (c540 a b) * TCGen.eval a b TCGen.a = (c866 a b) := rfl
theorem p2538 : (c866 a b) * TCGen.eval a b TCGen.b = (c867 a b) := rfl
theorem p2540 : (c867 a b) * TCGen.eval a b TCGen.a = (c815 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p26 a b)) (p120 a b)) (p1521 a b)) (p1225 a b)) (p1561 a b)) (p1563 a b)) (p2536 a b)) (p2538 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p25 a b)) (p23 a b)) (p1746 a b)) (p1535 a b)) (p2196 a b)) (p2283 a b)) (p2409 a b)) rfl
theorem p2542 : (c247 a b) * TCGen.eval a b TCGen.a = (c868 a b) := rfl
theorem p2544 : (c868 a b) * TCGen.eval a b TCGen.B = (c869 a b) := rfl
theorem p2546 : (c869 a b) * TCGen.eval a b TCGen.a = (c870 a b) := rfl
theorem p2547 : (c870 a b) * TCGen.eval a b TCGen.A = (c869 a b) := tc_inv a b (p2546 a b)
theorem p2548 : (c870 a b) * TCGen.eval a b TCGen.a = (c871 a b) := rfl
theorem p2549 : (c871 a b) * TCGen.eval a b TCGen.A = (c870 a b) := tc_inv a b (p2548 a b)
theorem p2550 : (c871 a b) * TCGen.eval a b TCGen.a = (c872 a b) := rfl
theorem p2551 : (c872 a b) * TCGen.eval a b TCGen.A = (c871 a b) := tc_inv a b (p2550 a b)
theorem p2552 : (c872 a b) * TCGen.eval a b TCGen.B = (c873 a b) := rfl
theorem p2553 : (c873 a b) * TCGen.eval a b TCGen.b = (c872 a b) := tc_inv a b (p2552 a b)
theorem p2554 : (c873 a b) * TCGen.eval a b TCGen.a = (c823 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p26 a b)) (p120 a b)) (p1521 a b)) (p53 a b)) (p1531 a b)) (p633 a b)) (p2542 a b)) (p2544 a b)) (p2546 a b)) (p2548 a b)) (p2550 a b)) (p2552 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p334 a b)) (p1336 a b)) (p2431 a b)) rfl
theorem p2555 : (c823 a b) * TCGen.eval a b TCGen.A = (c873 a b) := tc_inv a b (p2554 a b)
theorem p2556 : (c455 a b) * TCGen.eval a b TCGen.A = (c874 a b) := rfl
theorem p2557 : (c874 a b) * TCGen.eval a b TCGen.a = (c455 a b) := tc_inv a b (p2556 a b)
theorem p2559 : (c543 a b) * TCGen.eval a b TCGen.a = (c875 a b) := rfl
theorem p2560 : (c875 a b) * TCGen.eval a b TCGen.A = (c543 a b) := tc_inv a b (p2559 a b)
theorem p2561 : (c875 a b) * TCGen.eval a b TCGen.b = (c876 a b) := rfl
theorem p2562 : (c876 a b) * TCGen.eval a b TCGen.B = (c875 a b) := tc_inv a b (p2561 a b)
theorem p2563 : (c876 a b) * TCGen.eval a b TCGen.b = (c877 a b) := rfl
theorem p2564 : (c877 a b) * TCGen.eval a b TCGen.B = (c876 a b) := tc_inv a b (p2563 a b)
theorem p2565 : (c877 a b) * TCGen.eval a b TCGen.a = (c878 a b) := rfl
theorem p2566 : (c878 a b) * TCGen.eval a b TCGen.A = (c877 a b) := tc_inv a b (p2565 a b)
theorem p2567 : (c878 a b) * TCGen.eval a b TCGen.a = (c879 a b) := rfl
theorem p2568 : (c879 a b) * TCGen.eval a b TCGen.A = (c878 a b) := tc_inv a b (p2567 a b)
theorem p2569 : (c879 a b) * TCGen.eval a b TCGen.b = (c801 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p26 a b)) (p120 a b)) (p1006 a b)) (p1008 a b)) (p1591 a b)) (p2559 a b)) (p2561 a b)) (p2563 a b)) (p2565 a b)) (p2567 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p25 a b)) (p1790 a b)) (p1796 a b)) (p2259 a b)) (p2352 a b)) rfl
theorem p2570 : (c801 a b) * TCGen.eval a b TCGen.B = (c879 a b) := tc_inv a b (p2569 a b)
theorem p2571 : (c875 a b) * TCGen.eval a b TCGen.B = (c880 a b) := rfl
theorem p2572 : (c880 a b) * TCGen.eval a b TCGen.b = (c875 a b) := tc_inv a b (p2571 a b)
theorem p2573 : (c880 a b) * TCGen.eval a b TCGen.B = (c881 a b) := rfl
theorem p2574 : (c881 a b) * TCGen.eval a b TCGen.b = (c880 a b) := tc_inv a b (p2573 a b)
theorem p2575 : (c881 a b) * TCGen.eval a b TCGen.a = (c882 a b) := rfl
theorem p2577 : (c882 a b) * TCGen.eval a b TCGen.a = (c883 a b) := rfl
theorem p2578 : (c883 a b) * TCGen.eval a b TCGen.A = (c882 a b) := tc_inv a b (p2577 a b)
theorem p2579 : (c883 a b) * TCGen.eval a b TCGen.B = (c884 a b) := rfl
theorem p2580 : (c884 a b) * TCGen.eval a b TCGen.b = (c883 a b) := tc_inv a b (p2579 a b)
theorem p2581 : (c884 a b) * TCGen.eval a b TCGen.B = (c766 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p26 a b)) (p120 a b)) (p1547 a b)) (p1582 a b)) (p1591 a b)) (p2559 a b)) (p2571 a b)) (p2573 a b)) (p2575 a b)) (p2577 a b)) (p2579 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p334 a b)) (p332 a b)) (p1796 a b)) (p2259 a b)) rfl
theorem p2582 : (c766 a b) * TCGen.eval a b TCGen.b = (c884 a b) := tc_inv a b (p2581 a b)
theorem p2583 : (c125 a b) * TCGen.eval a b TCGen.a = (c885 a b) := rfl
theorem p2584 : (c885 a b) * TCGen.eval a b TCGen.A = (c125 a b) := tc_inv a b (p2583 a b)
theorem p2585 : (c885 a b) * TCGen.eval a b TCGen.B = (c886 a b) := rfl
theorem p2586 : (c886 a b) * TCGen.eval a b TCGen.b = (c885 a b) := tc_inv a b (p2585 a b)
theorem p2587 : (c886 a b) * TCGen.eval a b TCGen.a = (c887 a b) := rfl
theorem p2588 : (c887 a b) * TCGen.eval a b TCGen.A = (c886 a b) := tc_inv a b (p2587 a b)
theorem p2589 : (c887 a b) * TCGen.eval a b TCGen.b = (c888 a b) := rfl
theorem p2590 : (c888 a b) * TCGen.eval a b TCGen.B = (c887 a b) := tc_inv a b (p2589 a b)
theorem p2591 : (c888 a b) * TCGen.eval a b TCGen.a = (c889 a b) := rfl
theorem p2592 : (c889 a b) * TCGen.eval a b TCGen.A = (c888 a b) := tc_inv a b (p2591 a b)
theorem p2593 : (c889 a b) * TCGen.eval a b TCGen.B = (c890 a b) := rfl
theorem p2594 : (c890 a b) * TCGen.eval a b TCGen.b = (c889 a b) := tc_inv a b (p2593 a b)
theorem p2595 : (c890 a b) * TCGen.eval a b TCGen.a = (c528 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p26 a b)) (p14 a b)) (p0 a b)) (p28 a b)) (p30 a b)) (p311 a b)) (p2583 a b)) (p2585 a b)) (p2587 a b)) (p2589 a b)) (p2591 a b)) (p2593 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p334 a b)) (p1336 a b)) (p1809 a b)) rfl
theorem p2596 : (c528 a b) * TCGen.eval a b TCGen.A = (c890 a b) := tc_inv a b (p2595 a b)
theorem p2597 : (c174 a b) * TCGen.eval a b TCGen.b = (c891 a b) := rfl
theorem p2598 : (c891 a b) * TCGen.eval a b TCGen.B = (c174 a b) := tc_inv a b (p2597 a b)
theorem p2599 : (c891 a b) * TCGen.eval a b TCGen.a = (c892 a b) := rfl
theorem p2600 : (c892 a b) * TCGen.eval a b TCGen.A = (c891 a b) := tc_inv a b (p2599 a b)
theorem p2601 : (c892 a b) * TCGen.eval a b TCGen.b = (c893 a b) := rfl
theorem p2602 : (c893 a b) * TCGen.eval a b TCGen.B = (c892 a b) := tc_inv a b (p2601 a b)
theorem p2603 : (c893 a b) * TCGen.eval a b TCGen.A = (c813 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p26 a b)) (p14 a b)) (p7 a b)) (p126 a b)) (p129 a b)) (p444 a b)) (p446 a b)) (p2597 a b)) (p2599 a b)) (p2601 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p25 a b)) (p342 a b)) (p2196 a b)) (p2283 a b)) (p2412 a b)) rfl
theorem p2604 : (c813 a b) * TCGen.eval a b TCGen.a = (c893 a b) := tc_inv a b (p2603 a b)
theorem p2605 : (c314 a b) * TCGen.eval a b TCGen.A = (c894 a b) := rfl
theorem p2606 : (c894 a b) * TCGen.eval a b TCGen.a = (c314 a b) := tc_inv a b (p2605 a b)
theorem p2607 : (c894 a b) * TCGen.eval a b TCGen.B = (c895 a b) := rfl
theorem p2608 : (c895 a b) * TCGen.eval a b TCGen.b = (c894 a b) := tc_inv a b (p2607 a b)
theorem p2609 : (c895 a b) * TCGen.eval a b TCGen.a = (c896 a b) := rfl
theorem p2610 : (c896 a b) * TCGen.eval a b TCGen.A = (c895 a b) := tc_inv a b (p2609 a b)
theorem p2611 : (c896 a b) * TCGen.eval a b TCGen.b = (c897 a b) := rfl
theorem p2612 : (c897 a b) * TCGen.eval a b TCGen.B = (c896 a b) := tc_inv a b (p2611 a b)
theorem p2613 : (c897 a b) * TCGen.eval a b TCGen.A = (c898 a b) := rfl
theorem p2615 : (c898 a b) * TCGen.eval a b TCGen.B = (c899 a b) := rfl
theorem p2617 : (c899 a b) * TCGen.eval a b TCGen.a = (c750 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p26 a b)) (p14 a b)) (p7 a b)) (p123 a b)) (p147 a b)) (p822 a b)) (p2605 a b)) (p2607 a b)) (p2609 a b)) (p2611 a b)) (p2613 a b)) (p2615 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c11 a b)) (p334 a b)) (p1491 a b)) (p2214 a b)) rfl
theorem p2618 : (c750 a b) * TCGen.eval a b TCGen.A = (c899 a b) := tc_inv a b (p2617 a b)
theorem p2619 : (c263 a b) * TCGen.eval a b TCGen.a = (c12 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p335 a b)) (p688 a b)) (path_nil a b (c12 a b)) rfl
theorem p2620 : (c263 a b) = (c35 a b) := tc_col_i a b (p2619 a b) (p87 a b) rfl
theorem p2621 : (c35 a b) = (c263 a b) := tc_sym (p2620 a b)
theorem p2622 : (c263 a b) = (c35 a b) := tc_sym (p2621 a b)
theorem p2623 : (c35 a b) = (c263 a b) := tc_sym (p2622 a b)
theorem p2624 : (c72 a b) = (c135 a b) := tc_col a b (p2623 a b) (p182 a b) (p689 a b)
theorem p2625 : (c135 a b) = (c72 a b) := tc_sym (p2624 a b)
theorem p2626 : (c35 a b) = (c263 a b) := tc_sym (p2622 a b)
theorem p2627 : (c70 a b) = (c264 a b) := tc_col a b (p2626 a b) (p185 a b) (p690 a b)
theorem p2628 : (c264 a b) = (c70 a b) := tc_sym (p2627 a b)
theorem p2629 : (c72 a b) = (c135 a b) := tc_sym (p2625 a b)
theorem p2630 : (c164 a b) = (c13 a b) := tc_col a b (p2629 a b) (p425 a b) (p336 a b)
theorem p2631 : (c13 a b) = (c164 a b) := tc_sym (p2630 a b)
theorem p2632 : (c164 a b) = (c13 a b) := tc_sym (p2631 a b)
theorem p2633 : (c72 a b) = (c135 a b) := tc_sym (p2625 a b)
theorem p2634 : (c145 a b) = (c332 a b) := tc_col a b (p2633 a b) (p364 a b) (p869 a b)
theorem p2635 : (c332 a b) = (c145 a b) := tc_sym (p2634 a b)
theorem p2636 : (c70 a b) = (c264 a b) := tc_sym (p2628 a b)
theorem p2637 : (c237 a b) = (c265 a b) := tc_col a b (p2636 a b) (p606 a b) (p692 a b)
theorem p2638 : (c265 a b) = (c237 a b) := tc_sym (p2637 a b)
theorem p2639 : (c13 a b) = (c164 a b) := tc_sym (p2632 a b)
theorem p2640 : (c13 a b) * TCGen.eval a b TCGen.a = (c72 a b) := tc_cong a b (p2639 a b) (p424 a b) rfl
theorem p2641 : (c72 a b) * TCGen.eval a b TCGen.A = (c13 a b) := tc_inv a b (p2640 a b)
theorem p2642 : (c13 a b) = (c164 a b) := tc_sym (p2632 a b)
theorem p2643 : (c14 a b) = (c163 a b) := tc_col a b (p2642 a b) (p32 a b) (p423 a b)
theorem p2644 : (c163 a b) = (c14 a b) := tc_sym (p2643 a b)
theorem p2645 : (c145 a b) = (c332 a b) := tc_sym (p2635 a b)
theorem p2646 : (c145 a b) * TCGen.eval a b TCGen.a = (c333 a b) := tc_cong a b (p2645 a b) (p871 a b) rfl
theorem p2647 : (c333 a b) * TCGen.eval a b TCGen.A = (c145 a b) := tc_inv a b (p2646 a b)
theorem p2648 : (c237 a b) = (c265 a b) := tc_sym (p2638 a b)
theorem p2649 : (c237 a b) * TCGen.eval a b TCGen.a = (c266 a b) := tc_cong a b (p2648 a b) (p694 a b) rfl
theorem p2650 : (c266 a b) * TCGen.eval a b TCGen.A = (c237 a b) := tc_inv a b (p2649 a b)
theorem p2651 : (c14 a b) = (c163 a b) := tc_sym (p2644 a b)
theorem p2652 : (c217 a b) = (c162 a b) := tc_col a b (p2651 a b) (p561 a b) (p421 a b)
theorem p2653 : (c162 a b) = (c217 a b) := tc_sym (p2652 a b)
theorem p2654 : (c217 a b) = (c162 a b) := tc_sym (p2653 a b)
theorem p2655 : (c162 a b) = (c217 a b) := tc_sym (p2654 a b)
theorem p2656 : (c162 a b) * TCGen.eval a b TCGen.a = (c14 a b) := tc_cong a b (p2655 a b) (p560 a b) rfl
theorem p2657 : (c14 a b) * TCGen.eval a b TCGen.A = (c162 a b) := tc_inv a b (p2656 a b)
theorem p2658 : (c162 a b) = (c217 a b) := tc_sym (p2654 a b)
theorem p2659 : (c162 a b) * TCGen.eval a b TCGen.B = (c216 a b) := tc_cong a b (p2658 a b) (p559 a b) rfl
theorem p2660 : (c216 a b) * TCGen.eval a b TCGen.b = (c162 a b) := tc_inv a b (p2659 a b)
theorem p2661 : (c885 a b) * TCGen.eval a b TCGen.b = (c639 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p311 a b)) (p2583 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p90 a b)) (p76 a b)) (p399 a b)) (p1921 a b)) rfl
theorem p2662 : (c639 a b) * TCGen.eval a b TCGen.B = (c885 a b) := tc_inv a b (p2661 a b)
theorem p2663 : (c631 a b) * TCGen.eval a b TCGen.a = (c900 a b) := rfl
theorem p2664 : (c900 a b) * TCGen.eval a b TCGen.A = (c631 a b) := tc_inv a b (p2663 a b)
theorem p2665 : (c900 a b) * TCGen.eval a b TCGen.a = (c901 a b) := rfl
theorem p2666 : (c901 a b) * TCGen.eval a b TCGen.A = (c900 a b) := tc_inv a b (p2665 a b)
theorem p2667 : (c901 a b) * TCGen.eval a b TCGen.b = (c902 a b) := rfl
theorem p2668 : (c902 a b) * TCGen.eval a b TCGen.B = (c901 a b) := tc_inv a b (p2667 a b)
theorem p2669 : (c902 a b) * TCGen.eval a b TCGen.a = (c903 a b) := rfl
theorem p2670 : (c903 a b) * TCGen.eval a b TCGen.A = (c902 a b) := tc_inv a b (p2669 a b)
theorem p2671 : (c903 a b) * TCGen.eval a b TCGen.a = (c185 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p2640 a b)) (p1903 a b)) (p2663 a b)) (p2665 a b)) (p2667 a b)) (p2669 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p90 a b)) (p76 a b)) (p483 a b)) (p481 a b)) rfl
theorem p2672 : (c185 a b) * TCGen.eval a b TCGen.A = (c903 a b) := tc_inv a b (p2671 a b)
theorem p2673 : (c125 a b) * TCGen.eval a b TCGen.A = (c904 a b) := rfl
theorem p2674 : (c904 a b) * TCGen.eval a b TCGen.a = (c125 a b) := tc_inv a b (p2673 a b)
theorem p2675 : (c126 a b) * TCGen.eval a b TCGen.A = (c905 a b) := rfl
theorem p2676 : (c905 a b) * TCGen.eval a b TCGen.a = (c126 a b) := tc_inv a b (p2675 a b)
theorem p2677 : (c905 a b) * TCGen.eval a b TCGen.a = (c139 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p311 a b)) (p2673 a b)) (p2674 a b)) (p313 a b)) (p2675 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p32 a b)) (p2657 a b)) (p2656 a b)) (p345 a b)) rfl
theorem p2678 : (c126 a b) = (c139 a b) := tc_col a b rfl (p2676 a b) (p2677 a b)
theorem p2679 : (c139 a b) = (c126 a b) := tc_sym (p2678 a b)
theorem p2680 : (c126 a b) = (c139 a b) := tc_sym (p2679 a b)
theorem p2681 : (c127 a b) = (c14 a b) := tc_col a b (p2680 a b) (p315 a b) (p346 a b)
theorem p2682 : (c14 a b) = (c127 a b) := tc_sym (p2681 a b)
theorem p2683 : (c127 a b) = (c14 a b) := tc_sym (p2682 a b)
theorem p2684 : (c14 a b) = (c127 a b) := tc_sym (p2683 a b)
theorem p2685 : (c15 a b) = (c128 a b) := tc_col a b (p2684 a b) (p34 a b) (p317 a b)
theorem p2686 : (c128 a b) = (c15 a b) := tc_sym (p2685 a b)
theorem p2687 : (c14 a b) = (c127 a b) := tc_sym (p2683 a b)
theorem p2688 : (c14 a b) * TCGen.eval a b TCGen.B = (c126 a b) := tc_cong a b (p2687 a b) (p316 a b) rfl
theorem p2689 : (c126 a b) * TCGen.eval a b TCGen.b = (c14 a b) := tc_inv a b (p2688 a b)
theorem p2690 : (c15 a b) = (c128 a b) := tc_sym (p2686 a b)
theorem p2691 : (c142 a b) = (c129 a b) := tc_col a b (p2690 a b) (p354 a b) (p319 a b)
theorem p2692 : (c129 a b) = (c142 a b) := tc_sym (p2691 a b)
theorem p2693 : (c142 a b) = (c129 a b) := tc_sym (p2692 a b)
theorem p2694 : (c129 a b) = (c142 a b) := tc_sym (p2693 a b)
theorem p2695 : (c545 a b) = (c547 a b) := tc_col a b (p2694 a b) (p1598 a b) (p1604 a b)
theorem p2696 : (c547 a b) = (c545 a b) := tc_sym (p2695 a b)
theorem p2697 : (c129 a b) = (c142 a b) := tc_sym (p2693 a b)
theorem p2698 : (c105 a b) = (c533 a b) := tc_col a b (p2697 a b) (p321 a b) (p1488 a b)
theorem p2699 : (c533 a b) = (c105 a b) := tc_sym (p2698 a b)
theorem p2700 : (c129 a b) = (c142 a b) := tc_sym (p2693 a b)
theorem p2701 : (c129 a b) * TCGen.eval a b TCGen.B = (c15 a b) := tc_cong a b (p2700 a b) (p355 a b) rfl
theorem p2702 : (c15 a b) * TCGen.eval a b TCGen.b = (c129 a b) := tc_inv a b (p2701 a b)
theorem p2703 : (c545 a b) = (c547 a b) := tc_sym (p2696 a b)
theorem p2704 : (c545 a b) * TCGen.eval a b TCGen.b = (c546 a b) := tc_cong a b (p2703 a b) (p1602 a b) rfl
theorem p2705 : (c546 a b) * TCGen.eval a b TCGen.B = (c545 a b) := tc_inv a b (p2704 a b)
theorem p2706 : (c105 a b) = (c533 a b) := tc_sym (p2699 a b)
theorem p2707 : (c104 a b) = (c532 a b) := tc_col a b (p2706 a b) (p266 a b) (p1486 a b)
theorem p2708 : (c532 a b) = (c104 a b) := tc_sym (p2707 a b)
theorem p2709 : (c104 a b) = (c532 a b) := tc_sym (p2708 a b)
theorem p2710 : (c103 a b) = (c531 a b) := tc_col a b (p2709 a b) (p264 a b) (p1484 a b)
theorem p2711 : (c531 a b) = (c103 a b) := tc_sym (p2710 a b)
theorem p2712 : (c103 a b) = (c531 a b) := tc_sym (p2711 a b)
theorem p2713 : (c103 a b) * TCGen.eval a b TCGen.b = (c506 a b) := tc_cong a b (p2712 a b) (p1482 a b) rfl
theorem p2714 : (c506 a b) * TCGen.eval a b TCGen.B = (c103 a b) := tc_inv a b (p2713 a b)
theorem p2715 : (c126 a b) * TCGen.eval a b TCGen.a = (c906 a b) := rfl
theorem p2716 : (c906 a b) * TCGen.eval a b TCGen.A = (c126 a b) := tc_inv a b (p2715 a b)
theorem p2717 : (c906 a b) * TCGen.eval a b TCGen.b = (c907 a b) := rfl
theorem p2718 : (c907 a b) * TCGen.eval a b TCGen.B = (c906 a b) := tc_inv a b (p2717 a b)
theorem p2719 : (c907 a b) * TCGen.eval a b TCGen.b = (c908 a b) := rfl
theorem p2720 : (c908 a b) * TCGen.eval a b TCGen.B = (c907 a b) := tc_inv a b (p2719 a b)
theorem p2721 : (c908 a b) * TCGen.eval a b TCGen.a = (c231 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p311 a b)) (p313 a b)) (p2715 a b)) (p2717 a b)) (p2719 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p90 a b)) (p75 a b)) (p72 a b)) (p289 a b)) (p593 a b)) rfl
theorem p2722 : (c231 a b) * TCGen.eval a b TCGen.A = (c908 a b) := tc_inv a b (p2721 a b)
theorem p2723 : (c906 a b) * TCGen.eval a b TCGen.B = (c909 a b) := rfl
theorem p2724 : (c909 a b) * TCGen.eval a b TCGen.b = (c906 a b) := tc_inv a b (p2723 a b)
theorem p2725 : (c909 a b) * TCGen.eval a b TCGen.B = (c910 a b) := rfl
theorem p2726 : (c910 a b) * TCGen.eval a b TCGen.b = (c909 a b) := tc_inv a b (p2725 a b)
theorem p2727 : (c910 a b) * TCGen.eval a b TCGen.a = (c241 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p32 a b)) (p2688 a b)) (p2715 a b)) (p2723 a b)) (p2725 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p29 a b)) (p16 a b)) (p72 a b)) (p227 a b)) (p618 a b)) rfl
theorem p2728 : (c241 a b) * TCGen.eval a b TCGen.A = (c910 a b) := tc_inv a b (p2727 a b)
theorem p2729 : (c585 a b) * TCGen.eval a b TCGen.a = (c911 a b) := rfl
theorem p2730 : (c911 a b) * TCGen.eval a b TCGen.A = (c585 a b) := tc_inv a b (p2729 a b)
theorem p2731 : (c911 a b) * TCGen.eval a b TCGen.a = (c912 a b) := rfl
theorem p2732 : (c912 a b) * TCGen.eval a b TCGen.A = (c911 a b) := tc_inv a b (p2731 a b)
theorem p2733 : (c912 a b) * TCGen.eval a b TCGen.b = (c913 a b) := rfl
theorem p2734 : (c913 a b) * TCGen.eval a b TCGen.B = (c912 a b) := tc_inv a b (p2733 a b)
theorem p2735 : (c913 a b) * TCGen.eval a b TCGen.a = (c914 a b) := rfl
theorem p2736 : (c914 a b) * TCGen.eval a b TCGen.A = (c913 a b) := tc_inv a b (p2735 a b)
theorem p2737 : (c914 a b) * TCGen.eval a b TCGen.a = (c915 a b) := rfl
theorem p2738 : (c915 a b) * TCGen.eval a b TCGen.A = (c914 a b) := tc_inv a b (p2737 a b)
theorem p2739 : (c915 a b) * TCGen.eval a b TCGen.a = (c916 a b) := rfl
theorem p2740 : (c916 a b) * TCGen.eval a b TCGen.A = (c915 a b) := tc_inv a b (p2739 a b)
theorem p2741 : (c916 a b) * TCGen.eval a b TCGen.b = (c607 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p2640 a b)) (p183 a b)) (p605 a b)) (p1696 a b)) (p2729 a b)) (p2731 a b)) (p2733 a b)) (p2735 a b)) (p2737 a b)) (p2739 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p90 a b)) (p76 a b)) (p483 a b)) (p1839 a b)) rfl
theorem p2742 : (c607 a b) * TCGen.eval a b TCGen.B = (c916 a b) := tc_inv a b (p2741 a b)
theorem p2743 : (c631 a b) * TCGen.eval a b TCGen.A = (c917 a b) := rfl
theorem p2744 : (c917 a b) * TCGen.eval a b TCGen.a = (c631 a b) := tc_inv a b (p2743 a b)
theorem p2745 : (c900 a b) * TCGen.eval a b TCGen.b = (c918 a b) := rfl
theorem p2746 : (c918 a b) * TCGen.eval a b TCGen.B = (c900 a b) := tc_inv a b (p2745 a b)
theorem p2747 : (c918 a b) * TCGen.eval a b TCGen.A = (c919 a b) := rfl
theorem p2748 : (c919 a b) * TCGen.eval a b TCGen.a = (c918 a b) := tc_inv a b (p2747 a b)
theorem p2749 : (c918 a b) * TCGen.eval a b TCGen.a = (c216 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p2640 a b)) (p1903 a b)) (p2743 a b)) (p2744 a b)) (p2663 a b)) (p2745 a b)) (p2747 a b)) (p2748 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p32 a b)) (p2657 a b)) (p1077 a b)) (p1076 a b)) (p2659 a b)) rfl
theorem p2750 : (c216 a b) * TCGen.eval a b TCGen.A = (c918 a b) := tc_inv a b (p2749 a b)
theorem p2751 : (c630 a b) * TCGen.eval a b TCGen.a = (c920 a b) := rfl
theorem p2753 : (c920 a b) * TCGen.eval a b TCGen.a = (c921 a b) := rfl
theorem p2754 : (c921 a b) * TCGen.eval a b TCGen.A = (c920 a b) := tc_inv a b (p2753 a b)
theorem p2755 : (c921 a b) * TCGen.eval a b TCGen.b = (c922 a b) := rfl
theorem p2757 : (c922 a b) * TCGen.eval a b TCGen.b = (c923 a b) := rfl
theorem p2758 : (c923 a b) * TCGen.eval a b TCGen.B = (c922 a b) := tc_inv a b (p2757 a b)
theorem p2759 : (c923 a b) * TCGen.eval a b TCGen.a = (c666 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p2640 a b)) (p1903 a b)) (p1901 a b)) (p2751 a b)) (p2753 a b)) (p2755 a b)) (p2757 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p90 a b)) (p75 a b)) (p72 a b)) (p224 a b)) (p1751 a b)) (p1996 a b)) (p1986 a b)) rfl
theorem p2760 : (c666 a b) * TCGen.eval a b TCGen.A = (c923 a b) := tc_inv a b (p2759 a b)
theorem p2761 : (c333 a b) * TCGen.eval a b TCGen.B = (c924 a b) := rfl
theorem p2762 : (c924 a b) * TCGen.eval a b TCGen.b = (c333 a b) := tc_inv a b (p2761 a b)
theorem p2763 : (c924 a b) * TCGen.eval a b TCGen.A = (c925 a b) := rfl
theorem p2764 : (c925 a b) * TCGen.eval a b TCGen.a = (c924 a b) := tc_inv a b (p2763 a b)
theorem p2765 : (c924 a b) * TCGen.eval a b TCGen.a = (c926 a b) := rfl
theorem p2766 : (c926 a b) * TCGen.eval a b TCGen.A = (c924 a b) := tc_inv a b (p2765 a b)
theorem p2767 : (c926 a b) * TCGen.eval a b TCGen.B = (c927 a b) := rfl
theorem p2768 : (c927 a b) * TCGen.eval a b TCGen.b = (c926 a b) := tc_inv a b (p2767 a b)
theorem p2769 : (c927 a b) * TCGen.eval a b TCGen.A = (c928 a b) := rfl
theorem p2770 : (c928 a b) * TCGen.eval a b TCGen.a = (c927 a b) := tc_inv a b (p2769 a b)
theorem p2771 : (c928 a b) * TCGen.eval a b TCGen.a = (c904 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p2640 a b)) (p364 a b)) (p362 a b)) (p361 a b)) (p2646 a b)) (p2761 a b)) (p2763 a b)) (p2764 a b)) (p2765 a b)) (p2767 a b)) (p2769 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p311 a b)) (p2673 a b)) rfl
theorem p2772 : (c927 a b) = (c904 a b) := tc_col a b rfl (p2770 a b) (p2771 a b)
theorem p2773 : (c904 a b) = (c927 a b) := tc_sym (p2772 a b)
theorem p2774 : (c927 a b) = (c904 a b) := tc_sym (p2773 a b)
theorem p2775 : (c904 a b) = (c927 a b) := tc_sym (p2774 a b)
theorem p2776 : (c904 a b) * TCGen.eval a b TCGen.A = (c928 a b) := tc_cong a b (p2775 a b) (p2769 a b) rfl
theorem p2777 : (c928 a b) * TCGen.eval a b TCGen.a = (c904 a b) := tc_inv a b (p2776 a b)
theorem p2778 : (c904 a b) = (c927 a b) := tc_sym (p2774 a b)
theorem p2779 : (c904 a b) * TCGen.eval a b TCGen.b = (c926 a b) := tc_cong a b (p2778 a b) (p2768 a b) rfl
theorem p2780 : (c926 a b) * TCGen.eval a b TCGen.B = (c904 a b) := tc_inv a b (p2779 a b)
theorem p2781 : (c619 a b) * TCGen.eval a b TCGen.a = (c929 a b) := rfl
theorem p2782 : (c929 a b) * TCGen.eval a b TCGen.A = (c619 a b) := tc_inv a b (p2781 a b)
theorem p2783 : (c929 a b) * TCGen.eval a b TCGen.a = (c930 a b) := rfl
theorem p2785 : (c930 a b) * TCGen.eval a b TCGen.B = (c931 a b) := rfl
theorem p2787 : (c931 a b) * TCGen.eval a b TCGen.B = (c923 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p2640 a b)) (p364 a b)) (p1875 a b)) (p2781 a b)) (p2783 a b)) (p2785 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p29 a b)) (p16 a b)) (p72 a b)) (p224 a b)) (p372 a b)) (p1860 a b)) (p1986 a b)) (p2760 a b)) rfl
theorem p2788 : (c923 a b) * TCGen.eval a b TCGen.b = (c931 a b) := tc_inv a b (p2787 a b)
theorem p2789 : (c926 a b) * TCGen.eval a b TCGen.a = (c932 a b) := rfl
theorem p2790 : (c932 a b) * TCGen.eval a b TCGen.A = (c926 a b) := tc_inv a b (p2789 a b)
theorem p2791 : (c932 a b) * TCGen.eval a b TCGen.b = (c933 a b) := rfl
theorem p2792 : (c933 a b) * TCGen.eval a b TCGen.B = (c932 a b) := tc_inv a b (p2791 a b)
theorem p2793 : (c933 a b) * TCGen.eval a b TCGen.A = (c934 a b) := rfl
theorem p2794 : (c934 a b) * TCGen.eval a b TCGen.a = (c933 a b) := tc_inv a b (p2793 a b)
theorem p2795 : (c934 a b) * TCGen.eval a b TCGen.b = (c935 a b) := rfl
theorem p2796 : (c935 a b) * TCGen.eval a b TCGen.B = (c934 a b) := tc_inv a b (p2795 a b)
theorem p2797 : (c935 a b) * TCGen.eval a b TCGen.a = (c936 a b) := rfl
theorem p2798 : (c936 a b) * TCGen.eval a b TCGen.A = (c935 a b) := tc_inv a b (p2797 a b)
theorem p2799 : (c936 a b) * TCGen.eval a b TCGen.b = (c937 a b) := rfl
theorem p2800 : (c937 a b) * TCGen.eval a b TCGen.B = (c936 a b) := tc_inv a b (p2799 a b)
theorem p2801 : (c937 a b) * TCGen.eval a b TCGen.A = (c938 a b) := rfl
theorem p2802 : (c938 a b) * TCGen.eval a b TCGen.a = (c937 a b) := tc_inv a b (p2801 a b)
theorem p2803 : (c938 a b) * TCGen.eval a b TCGen.b = (c653 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p311 a b)) (p2673 a b)) (p2779 a b)) (p2789 a b)) (p2791 a b)) (p2793 a b)) (p2795 a b)) (p2797 a b)) (p2799 a b)) (p2801 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p90 a b)) (p92 a b)) (p106 a b)) (p1953 a b)) rfl
theorem p2804 : (c653 a b) * TCGen.eval a b TCGen.B = (c938 a b) := tc_inv a b (p2803 a b)
theorem p2805 : (c904 a b) * TCGen.eval a b TCGen.B = (c939 a b) := rfl
theorem p2806 : (c939 a b) * TCGen.eval a b TCGen.b = (c904 a b) := tc_inv a b (p2805 a b)
theorem p2807 : (c939 a b) * TCGen.eval a b TCGen.a = (c940 a b) := rfl
theorem p2808 : (c940 a b) * TCGen.eval a b TCGen.A = (c939 a b) := tc_inv a b (p2807 a b)
theorem p2809 : (c940 a b) * TCGen.eval a b TCGen.b = (c941 a b) := rfl
theorem p2810 : (c941 a b) * TCGen.eval a b TCGen.B = (c940 a b) := tc_inv a b (p2809 a b)
theorem p2811 : (c941 a b) * TCGen.eval a b TCGen.A = (c942 a b) := rfl
theorem p2812 : (c942 a b) * TCGen.eval a b TCGen.a = (c941 a b) := tc_inv a b (p2811 a b)
theorem p2813 : (c942 a b) * TCGen.eval a b TCGen.B = (c943 a b) := rfl
theorem p2814 : (c943 a b) * TCGen.eval a b TCGen.b = (c942 a b) := tc_inv a b (p2813 a b)
theorem p2815 : (c943 a b) * TCGen.eval a b TCGen.a = (c944 a b) := rfl
theorem p2816 : (c944 a b) * TCGen.eval a b TCGen.A = (c943 a b) := tc_inv a b (p2815 a b)
theorem p2817 : (c944 a b) * TCGen.eval a b TCGen.b = (c945 a b) := rfl
theorem p2818 : (c945 a b) * TCGen.eval a b TCGen.B = (c944 a b) := tc_inv a b (p2817 a b)
theorem p2819 : (c945 a b) * TCGen.eval a b TCGen.A = (c323 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p311 a b)) (p2673 a b)) (p2805 a b)) (p2807 a b)) (p2809 a b)) (p2811 a b)) (p2813 a b)) (p2815 a b)) (p2817 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p29 a b)) (p2 a b)) (p56 a b)) (p207 a b)) (p845 a b)) rfl
theorem p2820 : (c323 a b) * TCGen.eval a b TCGen.a = (c945 a b) := tc_inv a b (p2819 a b)
theorem p2821 : (c886 a b) * TCGen.eval a b TCGen.B = (c946 a b) := rfl
theorem p2822 : (c946 a b) * TCGen.eval a b TCGen.b = (c886 a b) := tc_inv a b (p2821 a b)
theorem p2823 : (c946 a b) * TCGen.eval a b TCGen.B = (c947 a b) := rfl
theorem p2824 : (c947 a b) * TCGen.eval a b TCGen.b = (c946 a b) := tc_inv a b (p2823 a b)
theorem p2825 : (c947 a b) * TCGen.eval a b TCGen.a = (c948 a b) := rfl
theorem p2826 : (c948 a b) * TCGen.eval a b TCGen.A = (c947 a b) := tc_inv a b (p2825 a b)
theorem p2827 : (c948 a b) * TCGen.eval a b TCGen.B = (c156 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p30 a b)) (p32 a b)) (p2688 a b)) (p314 a b)) (p2583 a b)) (p2585 a b)) (p2821 a b)) (p2823 a b)) (p2825 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c12 a b)) (p29 a b)) (p16 a b)) (p74 a b)) (p76 a b)) (p409 a b)) (p407 a b)) rfl
theorem p2828 : (c156 a b) * TCGen.eval a b TCGen.b = (c948 a b) := tc_inv a b (p2827 a b)
theorem p2829 : (c885 a b) * TCGen.eval a b TCGen.a = (c949 a b) := rfl
theorem p2830 : (c949 a b) * TCGen.eval a b TCGen.A = (c885 a b) := tc_inv a b (p2829 a b)
theorem p2831 : (c153 a b) * TCGen.eval a b TCGen.a = (c950 a b) := rfl
theorem p2832 : (c950 a b) * TCGen.eval a b TCGen.A = (c153 a b) := tc_inv a b (p2831 a b)
theorem p2834 : (c911 a b) * TCGen.eval a b TCGen.b = (c951 a b) := rfl
theorem p2835 : (c951 a b) * TCGen.eval a b TCGen.B = (c911 a b) := tc_inv a b (p2834 a b)
theorem p2836 : (c951 a b) * TCGen.eval a b TCGen.a = (c952 a b) := rfl
theorem p2837 : (c952 a b) * TCGen.eval a b TCGen.A = (c951 a b) := tc_inv a b (p2836 a b)
theorem p2838 : (c952 a b) * TCGen.eval a b TCGen.a = (c953 a b) := rfl
theorem p2839 : (c953 a b) * TCGen.eval a b TCGen.A = (c952 a b) := tc_inv a b (p2838 a b)
theorem p2840 : (c953 a b) * TCGen.eval a b TCGen.b = (c136 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p183 a b)) (p605 a b)) (p1696 a b)) (p2729 a b)) (p2834 a b)) (p2836 a b)) (p2838 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p32 a b)) (p2657 a b)) (p1077 a b)) rfl
theorem p2841 : (c136 a b) * TCGen.eval a b TCGen.B = (c953 a b) := tc_inv a b (p2840 a b)
theorem p2842 : (c266 a b) * TCGen.eval a b TCGen.B = (c954 a b) := rfl
theorem p2844 : (c954 a b) * TCGen.eval a b TCGen.a = (c955 a b) := rfl
theorem p2845 : (c955 a b) * TCGen.eval a b TCGen.A = (c954 a b) := tc_inv a b (p2844 a b)
theorem p2846 : (c955 a b) * TCGen.eval a b TCGen.a = (c956 a b) := rfl
theorem p2847 : (c956 a b) * TCGen.eval a b TCGen.A = (c955 a b) := tc_inv a b (p2846 a b)
theorem p2848 : (c956 a b) * TCGen.eval a b TCGen.B = (c928 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p183 a b)) (p185 a b)) (p606 a b)) (p2649 a b)) (p2842 a b)) (p2844 a b)) (p2846 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p311 a b)) (p2673 a b)) (p2776 a b)) rfl
theorem p2849 : (c928 a b) * TCGen.eval a b TCGen.b = (c956 a b) := tc_inv a b (p2848 a b)
theorem p2850 : (c630 a b) * TCGen.eval a b TCGen.b = (c145 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p1903 a b)) (p2743 a b)) (p2744 a b)) (p1901 a b)) (p1899 a b)) (p1898 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p364 a b)) (p362 a b)) (p361 a b)) rfl
theorem p2851 : (c630 a b) = (c619 a b) := tc_col_i a b (p2850 a b) (p1875 a b) rfl
theorem p2852 : (c619 a b) = (c630 a b) := tc_sym (p2851 a b)
theorem p2853 : (c630 a b) = (c619 a b) := tc_sym (p2852 a b)
theorem p2854 : (c619 a b) = (c630 a b) := tc_sym (p2853 a b)
theorem p2855 : (c929 a b) = (c920 a b) := tc_col a b (p2854 a b) (p2781 a b) (p2751 a b)
theorem p2856 : (c920 a b) = (c929 a b) := tc_sym (p2855 a b)
theorem p2857 : (c929 a b) = (c920 a b) := tc_sym (p2856 a b)
theorem p2858 : (c619 a b) = (c630 a b) := tc_sym (p2853 a b)
theorem p2859 : (c618 a b) = (c629 a b) := tc_col a b (p2858 a b) (p1873 a b) (p1899 a b)
theorem p2860 : (c629 a b) = (c618 a b) := tc_sym (p2859 a b)
theorem p2861 : (c619 a b) = (c630 a b) := tc_sym (p2853 a b)
theorem p2862 : (c619 a b) * TCGen.eval a b TCGen.B = (c631 a b) := tc_cong a b (p2861 a b) (p1900 a b) rfl
theorem p2863 : (c631 a b) * TCGen.eval a b TCGen.b = (c619 a b) := tc_inv a b (p2862 a b)
theorem p2864 : (c920 a b) = (c929 a b) := tc_sym (p2857 a b)
theorem p2865 : (c921 a b) = (c930 a b) := tc_col a b (p2864 a b) (p2753 a b) (p2783 a b)
theorem p2866 : (c930 a b) = (c921 a b) := tc_sym (p2865 a b)
theorem p2867 : (c920 a b) = (c929 a b) := tc_sym (p2857 a b)
theorem p2868 : (c920 a b) * TCGen.eval a b TCGen.A = (c619 a b) := tc_cong a b (p2867 a b) (p2782 a b) rfl
theorem p2869 : (c619 a b) * TCGen.eval a b TCGen.a = (c920 a b) := tc_inv a b (p2868 a b)
theorem p2870 : (c618 a b) = (c629 a b) := tc_sym (p2860 a b)
theorem p2871 : (c617 a b) = (c628 a b) := tc_col a b (p2870 a b) (p1871 a b) (p1897 a b)
theorem p2872 : (c628 a b) = (c617 a b) := tc_sym (p2871 a b)
theorem p2873 : (c921 a b) = (c930 a b) := tc_sym (p2866 a b)
theorem p2874 : (c921 a b) * TCGen.eval a b TCGen.B = (c931 a b) := tc_cong a b (p2873 a b) (p2785 a b) rfl
theorem p2875 : (c931 a b) * TCGen.eval a b TCGen.b = (c921 a b) := tc_inv a b (p2874 a b)
theorem p2876 : (c617 a b) = (c628 a b) := tc_sym (p2872 a b)
theorem p2877 : (c617 a b) * TCGen.eval a b TCGen.b = (c627 a b) := tc_cong a b (p2876 a b) (p1895 a b) rfl
theorem p2878 : (c627 a b) * TCGen.eval a b TCGen.B = (c617 a b) := tc_inv a b (p2877 a b)
theorem p2879 : (c920 a b) * TCGen.eval a b TCGen.b = (c957 a b) := rfl
theorem p2880 : (c957 a b) * TCGen.eval a b TCGen.B = (c920 a b) := tc_inv a b (p2879 a b)
theorem p2881 : (c957 a b) * TCGen.eval a b TCGen.b = (c958 a b) := rfl
theorem p2882 : (c958 a b) * TCGen.eval a b TCGen.B = (c957 a b) := tc_inv a b (p2881 a b)
theorem p2883 : (c958 a b) * TCGen.eval a b TCGen.a = (c959 a b) := rfl
theorem p2884 : (c959 a b) * TCGen.eval a b TCGen.A = (c958 a b) := tc_inv a b (p2883 a b)
theorem p2885 : (c959 a b) * TCGen.eval a b TCGen.b = (c960 a b) := rfl
theorem p2886 : (c960 a b) * TCGen.eval a b TCGen.B = (c959 a b) := tc_inv a b (p2885 a b)
theorem p2887 : (c960 a b) * TCGen.eval a b TCGen.b = (c905 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p1903 a b)) (p2863 a b)) (p2869 a b)) (p2879 a b)) (p2881 a b)) (p2883 a b)) (p2885 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p32 a b)) (p2688 a b)) (p2675 a b)) rfl
theorem p2888 : (c905 a b) * TCGen.eval a b TCGen.B = (c960 a b) := tc_inv a b (p2887 a b)
theorem p2889 : (c920 a b) * TCGen.eval a b TCGen.B = (c961 a b) := rfl
theorem p2890 : (c961 a b) * TCGen.eval a b TCGen.b = (c920 a b) := tc_inv a b (p2889 a b)
theorem p2891 : (c961 a b) * TCGen.eval a b TCGen.B = (c962 a b) := rfl
theorem p2892 : (c962 a b) * TCGen.eval a b TCGen.b = (c961 a b) := tc_inv a b (p2891 a b)
theorem p2893 : (c962 a b) * TCGen.eval a b TCGen.a = (c963 a b) := rfl
theorem p2894 : (c963 a b) * TCGen.eval a b TCGen.A = (c962 a b) := tc_inv a b (p2893 a b)
theorem p2895 : (c963 a b) * TCGen.eval a b TCGen.B = (c964 a b) := rfl
theorem p2896 : (c964 a b) * TCGen.eval a b TCGen.b = (c963 a b) := tc_inv a b (p2895 a b)
theorem p2897 : (c964 a b) * TCGen.eval a b TCGen.B = (c905 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p364 a b)) (p1875 a b)) (p2869 a b)) (p2889 a b)) (p2891 a b)) (p2893 a b)) (p2895 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p311 a b)) (p313 a b)) (p2675 a b)) rfl
theorem p2898 : (c905 a b) * TCGen.eval a b TCGen.b = (c964 a b) := tc_inv a b (p2897 a b)
theorem p2899 : (c674 a b) * TCGen.eval a b TCGen.B = (c965 a b) := rfl
theorem p2901 : (c965 a b) * TCGen.eval a b TCGen.a = (c966 a b) := rfl
theorem p2903 : (c966 a b) * TCGen.eval a b TCGen.a = (c967 a b) := rfl
theorem p2905 : (c967 a b) * TCGen.eval a b TCGen.a = (c968 a b) := rfl
theorem p2906 : (c968 a b) * TCGen.eval a b TCGen.A = (c967 a b) := tc_inv a b (p2905 a b)
theorem p2907 : (c968 a b) * TCGen.eval a b TCGen.B = (c969 a b) := rfl
theorem p2908 : (c969 a b) * TCGen.eval a b TCGen.b = (c968 a b) := tc_inv a b (p2907 a b)
theorem p2909 : (c969 a b) * TCGen.eval a b TCGen.a = (c928 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p183 a b)) (p88 a b)) (p90 a b)) (p92 a b)) (p928 a b)) (p2021 a b)) (p2899 a b)) (p2901 a b)) (p2903 a b)) (p2905 a b)) (p2907 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p311 a b)) (p2673 a b)) (p2776 a b)) rfl
theorem p2910 : (c928 a b) * TCGen.eval a b TCGen.A = (c969 a b) := tc_inv a b (p2909 a b)
theorem p2911 : (c236 a b) * TCGen.eval a b TCGen.A = (c970 a b) := rfl
theorem p2912 : (c970 a b) * TCGen.eval a b TCGen.a = (c236 a b) := tc_inv a b (p2911 a b)
theorem p2913 : (c585 a b) * TCGen.eval a b TCGen.b = (c971 a b) := rfl
theorem p2914 : (c971 a b) * TCGen.eval a b TCGen.B = (c585 a b) := tc_inv a b (p2913 a b)
theorem p2915 : (c971 a b) * TCGen.eval a b TCGen.A = (c972 a b) := rfl
theorem p2916 : (c972 a b) * TCGen.eval a b TCGen.a = (c971 a b) := tc_inv a b (p2915 a b)
theorem p2917 : (c971 a b) * TCGen.eval a b TCGen.a = (c973 a b) := rfl
theorem p2918 : (c973 a b) * TCGen.eval a b TCGen.A = (c971 a b) := tc_inv a b (p2917 a b)
theorem p2919 : (c973 a b) * TCGen.eval a b TCGen.b = (c144 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p183 a b)) (p605 a b)) (p2911 a b)) (p2912 a b)) (p1696 a b)) (p2913 a b)) (p2915 a b)) (p2916 a b)) (p2917 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p364 a b)) (p362 a b)) (p360 a b)) (p359 a b)) rfl
theorem p2920 : (c144 a b) * TCGen.eval a b TCGen.B = (c973 a b) := tc_inv a b (p2919 a b)
theorem p2921 : (c235 a b) * TCGen.eval a b TCGen.a = (c974 a b) := rfl
theorem p2922 : (c974 a b) * TCGen.eval a b TCGen.A = (c235 a b) := tc_inv a b (p2921 a b)
theorem p2923 : (c974 a b) * TCGen.eval a b TCGen.a = (c975 a b) := rfl
theorem p2924 : (c975 a b) * TCGen.eval a b TCGen.A = (c974 a b) := tc_inv a b (p2923 a b)
theorem p2925 : (c975 a b) * TCGen.eval a b TCGen.b = (c976 a b) := rfl
theorem p2926 : (c976 a b) * TCGen.eval a b TCGen.B = (c975 a b) := tc_inv a b (p2925 a b)
theorem p2927 : (c976 a b) * TCGen.eval a b TCGen.b = (c977 a b) := rfl
theorem p2928 : (c977 a b) * TCGen.eval a b TCGen.B = (c976 a b) := tc_inv a b (p2927 a b)
theorem p2929 : (c977 a b) * TCGen.eval a b TCGen.a = (c978 a b) := rfl
theorem p2930 : (c978 a b) * TCGen.eval a b TCGen.A = (c977 a b) := tc_inv a b (p2929 a b)
theorem p2931 : (c978 a b) * TCGen.eval a b TCGen.a = (c979 a b) := rfl
theorem p2932 : (c979 a b) * TCGen.eval a b TCGen.A = (c978 a b) := tc_inv a b (p2931 a b)
theorem p2933 : (c979 a b) * TCGen.eval a b TCGen.b = (c980 a b) := rfl
theorem p2934 : (c980 a b) * TCGen.eval a b TCGen.B = (c979 a b) := tc_inv a b (p2933 a b)
theorem p2935 : (c980 a b) * TCGen.eval a b TCGen.b = (c981 a b) := rfl
theorem p2936 : (c981 a b) * TCGen.eval a b TCGen.B = (c980 a b) := tc_inv a b (p2935 a b)
theorem p2937 : (c981 a b) * TCGen.eval a b TCGen.a = (c905 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p183 a b)) (p605 a b)) (p603 a b)) (p2921 a b)) (p2923 a b)) (p2925 a b)) (p2927 a b)) (p2929 a b)) (p2931 a b)) (p2933 a b)) (p2935 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p32 a b)) (p2688 a b)) (p2675 a b)) rfl
theorem p2938 : (c905 a b) * TCGen.eval a b TCGen.A = (c981 a b) := tc_inv a b (p2937 a b)
theorem p2939 : (c460 a b) * TCGen.eval a b TCGen.a = (c982 a b) := rfl
theorem p2940 : (c982 a b) * TCGen.eval a b TCGen.A = (c460 a b) := tc_inv a b (p2939 a b)
theorem p2941 : (c982 a b) * TCGen.eval a b TCGen.B = (c983 a b) := rfl
theorem p2942 : (c983 a b) * TCGen.eval a b TCGen.b = (c982 a b) := tc_inv a b (p2941 a b)
theorem p2943 : (c983 a b) * TCGen.eval a b TCGen.A = (c984 a b) := rfl
theorem p2944 : (c984 a b) * TCGen.eval a b TCGen.a = (c983 a b) := tc_inv a b (p2943 a b)
theorem p2945 : (c984 a b) * TCGen.eval a b TCGen.a = (c917 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p183 a b)) (p185 a b)) (p172 a b)) (p171 a b)) (p606 a b)) (p1255 a b)) (p1253 a b)) (p1252 a b)) (p2939 a b)) (p2941 a b)) (p2943 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p1903 a b)) (p2743 a b)) rfl
theorem p2946 : (c983 a b) = (c917 a b) := tc_col a b rfl (p2944 a b) (p2945 a b)
theorem p2947 : (c917 a b) = (c983 a b) := tc_sym (p2946 a b)
theorem p2948 : (c983 a b) = (c917 a b) := tc_sym (p2947 a b)
theorem p2949 : (c917 a b) = (c983 a b) := tc_sym (p2948 a b)
theorem p2950 : (c917 a b) * TCGen.eval a b TCGen.A = (c984 a b) := tc_cong a b (p2949 a b) (p2943 a b) rfl
theorem p2951 : (c984 a b) * TCGen.eval a b TCGen.a = (c917 a b) := tc_inv a b (p2950 a b)
theorem p2952 : (c917 a b) = (c983 a b) := tc_sym (p2948 a b)
theorem p2953 : (c917 a b) * TCGen.eval a b TCGen.b = (c982 a b) := tc_cong a b (p2952 a b) (p2942 a b) rfl
theorem p2954 : (c982 a b) * TCGen.eval a b TCGen.B = (c917 a b) := tc_inv a b (p2953 a b)
theorem p2955 : (c239 a b) * TCGen.eval a b TCGen.a = (c985 a b) := rfl
theorem p2957 : (c985 a b) * TCGen.eval a b TCGen.a = (c986 a b) := rfl
theorem p2959 : (c986 a b) * TCGen.eval a b TCGen.B = (c987 a b) := rfl
theorem p2961 : (c987 a b) * TCGen.eval a b TCGen.B = (c988 a b) := rfl
theorem p2962 : (c988 a b) * TCGen.eval a b TCGen.b = (c987 a b) := tc_inv a b (p2961 a b)
theorem p2963 : (c988 a b) * TCGen.eval a b TCGen.a = (c989 a b) := rfl
theorem p2965 : (c989 a b) * TCGen.eval a b TCGen.a = (c990 a b) := rfl
theorem p2967 : (c990 a b) * TCGen.eval a b TCGen.B = (c991 a b) := rfl
theorem p2968 : (c991 a b) * TCGen.eval a b TCGen.b = (c990 a b) := tc_inv a b (p2967 a b)
theorem p2969 : (c991 a b) * TCGen.eval a b TCGen.B = (c981 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p183 a b)) (p185 a b)) (p612 a b)) (p2955 a b)) (p2957 a b)) (p2959 a b)) (p2961 a b)) (p2963 a b)) (p2965 a b)) (p2967 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p311 a b)) (p313 a b)) (p2675 a b)) (p2938 a b)) rfl
theorem p2970 : (c981 a b) * TCGen.eval a b TCGen.b = (c991 a b) := tc_inv a b (p2969 a b)
theorem p2971 : (c900 a b) * TCGen.eval a b TCGen.B = (c992 a b) := rfl
theorem p2972 : (c992 a b) * TCGen.eval a b TCGen.b = (c900 a b) := tc_inv a b (p2971 a b)
theorem p2973 : (c992 a b) * TCGen.eval a b TCGen.a = (c993 a b) := rfl
theorem p2974 : (c993 a b) * TCGen.eval a b TCGen.A = (c992 a b) := tc_inv a b (p2973 a b)
theorem p2975 : (c993 a b) * TCGen.eval a b TCGen.b = (c994 a b) := rfl
theorem p2976 : (c994 a b) * TCGen.eval a b TCGen.B = (c993 a b) := tc_inv a b (p2975 a b)
theorem p2977 : (c994 a b) * TCGen.eval a b TCGen.a = (c995 a b) := rfl
theorem p2978 : (c995 a b) * TCGen.eval a b TCGen.A = (c994 a b) := tc_inv a b (p2977 a b)
theorem p2979 : (c995 a b) * TCGen.eval a b TCGen.B = (c996 a b) := rfl
theorem p2980 : (c996 a b) * TCGen.eval a b TCGen.b = (c995 a b) := tc_inv a b (p2979 a b)
theorem p2981 : (c996 a b) * TCGen.eval a b TCGen.a = (c997 a b) := rfl
theorem p2982 : (c997 a b) * TCGen.eval a b TCGen.A = (c996 a b) := tc_inv a b (p2981 a b)
theorem p2983 : (c997 a b) * TCGen.eval a b TCGen.b = (c998 a b) := rfl
theorem p2984 : (c998 a b) * TCGen.eval a b TCGen.B = (c997 a b) := tc_inv a b (p2983 a b)
theorem p2985 : (c998 a b) * TCGen.eval a b TCGen.a = (c999 a b) := rfl
theorem p2986 : (c999 a b) * TCGen.eval a b TCGen.A = (c998 a b) := tc_inv a b (p2985 a b)
theorem p2987 : (c999 a b) * TCGen.eval a b TCGen.B = (c1000 a b) := rfl
theorem p2988 : (c1000 a b) * TCGen.eval a b TCGen.b = (c999 a b) := tc_inv a b (p2987 a b)
theorem p2989 : (c1000 a b) * TCGen.eval a b TCGen.a = (c939 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p1903 a b)) (p2663 a b)) (p2971 a b)) (p2973 a b)) (p2975 a b)) (p2977 a b)) (p2979 a b)) (p2981 a b)) (p2983 a b)) (p2985 a b)) (p2987 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p311 a b)) (p2673 a b)) (p2805 a b)) rfl
theorem p2990 : (c939 a b) * TCGen.eval a b TCGen.A = (c1000 a b) := tc_inv a b (p2989 a b)
theorem p2991 : (c982 a b) * TCGen.eval a b TCGen.a = (c1001 a b) := rfl
theorem p2992 : (c1001 a b) * TCGen.eval a b TCGen.A = (c982 a b) := tc_inv a b (p2991 a b)
theorem p2993 : (c1001 a b) * TCGen.eval a b TCGen.b = (c1002 a b) := rfl
theorem p2994 : (c1002 a b) * TCGen.eval a b TCGen.B = (c1001 a b) := tc_inv a b (p2993 a b)
theorem p2995 : (c1002 a b) * TCGen.eval a b TCGen.A = (c1003 a b) := rfl
theorem p2996 : (c1003 a b) * TCGen.eval a b TCGen.a = (c1002 a b) := tc_inv a b (p2995 a b)
theorem p2997 : (c1003 a b) * TCGen.eval a b TCGen.b = (c438 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p1903 a b)) (p2743 a b)) (p2953 a b)) (p2991 a b)) (p2993 a b)) (p2995 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p32 a b)) (p34 a b)) (p36 a b)) (p71 a b)) (p1094 a b)) (p1096 a b)) (p1200 a b)) (p1202 a b)) rfl
theorem p2998 : (c438 a b) * TCGen.eval a b TCGen.B = (c1003 a b) := tc_inv a b (p2997 a b)
theorem p2999 : (c917 a b) * TCGen.eval a b TCGen.B = (c1004 a b) := rfl
theorem p3000 : (c1004 a b) * TCGen.eval a b TCGen.b = (c917 a b) := tc_inv a b (p2999 a b)
theorem p3001 : (c1004 a b) * TCGen.eval a b TCGen.a = (c1005 a b) := rfl
theorem p3002 : (c1005 a b) * TCGen.eval a b TCGen.A = (c1004 a b) := tc_inv a b (p3001 a b)
theorem p3003 : (c1005 a b) * TCGen.eval a b TCGen.b = (c1006 a b) := rfl
theorem p3004 : (c1006 a b) * TCGen.eval a b TCGen.B = (c1005 a b) := tc_inv a b (p3003 a b)
theorem p3005 : (c1006 a b) * TCGen.eval a b TCGen.A = (c1007 a b) := rfl
theorem p3006 : (c1007 a b) * TCGen.eval a b TCGen.a = (c1006 a b) := tc_inv a b (p3005 a b)
theorem p3007 : (c1007 a b) * TCGen.eval a b TCGen.B = (c1008 a b) := rfl
theorem p3009 : (c1008 a b) * TCGen.eval a b TCGen.a = (c1009 a b) := rfl
theorem p3011 : (c1009 a b) * TCGen.eval a b TCGen.b = (c1010 a b) := rfl
theorem p3012 : (c1010 a b) * TCGen.eval a b TCGen.B = (c1009 a b) := tc_inv a b (p3011 a b)
theorem p3013 : (c1010 a b) * TCGen.eval a b TCGen.A = (c1011 a b) := rfl
theorem p3014 : (c1011 a b) * TCGen.eval a b TCGen.a = (c1010 a b) := tc_inv a b (p3013 a b)
theorem p3015 : (c1011 a b) * TCGen.eval a b TCGen.B = (c1012 a b) := rfl
theorem p3016 : (c1012 a b) * TCGen.eval a b TCGen.b = (c1011 a b) := tc_inv a b (p3015 a b)
theorem p3017 : (c1012 a b) * TCGen.eval a b TCGen.a = (c886 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p1903 a b)) (p2743 a b)) (p2999 a b)) (p3001 a b)) (p3003 a b)) (p3005 a b)) (p3007 a b)) (p3009 a b)) (p3011 a b)) (p3013 a b)) (p3015 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p311 a b)) (p2583 a b)) (p2585 a b)) rfl
theorem p3018 : (c886 a b) * TCGen.eval a b TCGen.A = (c1012 a b) := tc_inv a b (p3017 a b)
theorem p3019 : (c333 a b) * TCGen.eval a b TCGen.b = (c1013 a b) := rfl
theorem p3020 : (c1013 a b) * TCGen.eval a b TCGen.B = (c333 a b) := tc_inv a b (p3019 a b)
theorem p3021 : (c1013 a b) * TCGen.eval a b TCGen.b = (c1014 a b) := rfl
theorem p3022 : (c1014 a b) * TCGen.eval a b TCGen.B = (c1013 a b) := tc_inv a b (p3021 a b)
theorem p3023 : (c1014 a b) * TCGen.eval a b TCGen.b = (c1015 a b) := rfl
theorem p3024 : (c1015 a b) * TCGen.eval a b TCGen.B = (c1014 a b) := tc_inv a b (p3023 a b)
theorem p3025 : (c1015 a b) * TCGen.eval a b TCGen.a = (c1016 a b) := rfl
theorem p3026 : (c1016 a b) * TCGen.eval a b TCGen.A = (c1015 a b) := tc_inv a b (p3025 a b)
theorem p3027 : (c1016 a b) * TCGen.eval a b TCGen.b = (c1017 a b) := rfl
theorem p3028 : (c1017 a b) * TCGen.eval a b TCGen.B = (c1016 a b) := tc_inv a b (p3027 a b)
theorem p3029 : (c1017 a b) * TCGen.eval a b TCGen.b = (c939 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p1903 a b)) (p2863 a b)) (p1874 a b)) (p2646 a b)) (p3019 a b)) (p3021 a b)) (p3023 a b)) (p3025 a b)) (p3027 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p32 a b)) (p2688 a b)) (p314 a b)) (p2673 a b)) (p2805 a b)) rfl
theorem p3030 : (c939 a b) * TCGen.eval a b TCGen.B = (c1017 a b) := tc_inv a b (p3029 a b)
theorem p3031 : (c992 a b) * TCGen.eval a b TCGen.B = (c1018 a b) := rfl
theorem p3032 : (c1018 a b) * TCGen.eval a b TCGen.b = (c992 a b) := tc_inv a b (p3031 a b)
theorem p3033 : (c1018 a b) * TCGen.eval a b TCGen.B = (c1019 a b) := rfl
theorem p3034 : (c1019 a b) * TCGen.eval a b TCGen.b = (c1018 a b) := tc_inv a b (p3033 a b)
theorem p3035 : (c1019 a b) * TCGen.eval a b TCGen.a = (c1020 a b) := rfl
theorem p3036 : (c1020 a b) * TCGen.eval a b TCGen.A = (c1019 a b) := tc_inv a b (p3035 a b)
theorem p3037 : (c1020 a b) * TCGen.eval a b TCGen.B = (c1021 a b) := rfl
theorem p3038 : (c1021 a b) * TCGen.eval a b TCGen.b = (c1020 a b) := tc_inv a b (p3037 a b)
theorem p3039 : (c1021 a b) * TCGen.eval a b TCGen.B = (c1022 a b) := rfl
theorem p3040 : (c1022 a b) * TCGen.eval a b TCGen.b = (c1021 a b) := tc_inv a b (p3039 a b)
theorem p3041 : (c1022 a b) * TCGen.eval a b TCGen.B = (c162 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p2640 a b)) (p364 a b)) (p1875 a b)) (p2862 a b)) (p2663 a b)) (p2971 a b)) (p3031 a b)) (p3033 a b)) (p3035 a b)) (p3037 a b)) (p3039 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c13 a b)) (p311 a b)) (p313 a b)) (p2689 a b)) (p2657 a b)) rfl
theorem p3042 : (c162 a b) * TCGen.eval a b TCGen.b = (c1022 a b) := tc_inv a b (p3041 a b)
theorem p3043 : (c924 a b) * TCGen.eval a b TCGen.B = (c1023 a b) := rfl
theorem p3044 : (c1023 a b) * TCGen.eval a b TCGen.b = (c924 a b) := tc_inv a b (p3043 a b)
theorem p3046 : (c216 a b) * TCGen.eval a b TCGen.B = (c1024 a b) := rfl
theorem p3047 : (c1024 a b) * TCGen.eval a b TCGen.b = (c216 a b) := tc_inv a b (p3046 a b)
theorem p3049 : (c918 a b) * TCGen.eval a b TCGen.b = (c1025 a b) := rfl
theorem p3050 : (c1025 a b) * TCGen.eval a b TCGen.B = (c918 a b) := tc_inv a b (p3049 a b)
theorem p3052 : (c926 a b) * TCGen.eval a b TCGen.b = (c1026 a b) := rfl
theorem p3053 : (c1026 a b) * TCGen.eval a b TCGen.B = (c926 a b) := tc_inv a b (p3052 a b)
theorem p3055 : (c129 a b) * TCGen.eval a b TCGen.a = (c1027 a b) := rfl
theorem p3056 : (c1027 a b) * TCGen.eval a b TCGen.A = (c129 a b) := tc_inv a b (p3055 a b)
theorem p3057 : (c1027 a b) * TCGen.eval a b TCGen.b = (c1028 a b) := rfl
theorem p3058 : (c1028 a b) * TCGen.eval a b TCGen.B = (c1027 a b) := tc_inv a b (p3057 a b)
theorem p3059 : (c1028 a b) * TCGen.eval a b TCGen.a = (c960 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p2702 a b)) (p3055 a b)) (p3057 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p2688 a b)) (p2675 a b)) (p2888 a b)) rfl
theorem p3060 : (c960 a b) * TCGen.eval a b TCGen.A = (c1028 a b) := tc_inv a b (p3059 a b)
theorem p3061 : (c376 a b) * TCGen.eval a b TCGen.a = (c1029 a b) := rfl
theorem p3062 : (c1029 a b) * TCGen.eval a b TCGen.A = (c376 a b) := tc_inv a b (p3061 a b)
theorem p3063 : (c1029 a b) * TCGen.eval a b TCGen.a = (c1030 a b) := rfl
theorem p3064 : (c1030 a b) * TCGen.eval a b TCGen.A = (c1029 a b) := tc_inv a b (p3063 a b)
theorem p3065 : (c1030 a b) * TCGen.eval a b TCGen.b = (c1031 a b) := rfl
theorem p3066 : (c1031 a b) * TCGen.eval a b TCGen.B = (c1030 a b) := tc_inv a b (p3065 a b)
theorem p3067 : (c1031 a b) * TCGen.eval a b TCGen.a = (c1032 a b) := rfl
theorem p3068 : (c1032 a b) * TCGen.eval a b TCGen.A = (c1031 a b) := tc_inv a b (p3067 a b)
theorem p3069 : (c1032 a b) * TCGen.eval a b TCGen.a = (c980 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p337 a b)) (p974 a b)) (p3061 a b)) (p3063 a b)) (p3065 a b)) (p3067 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p2688 a b)) (p2675 a b)) (p2938 a b)) (p2936 a b)) rfl
theorem p3070 : (c980 a b) * TCGen.eval a b TCGen.A = (c1032 a b) := tc_inv a b (p3069 a b)
theorem p3071 : (c953 a b) * TCGen.eval a b TCGen.a = (c1033 a b) := rfl
theorem p3072 : (c1033 a b) * TCGen.eval a b TCGen.A = (c953 a b) := tc_inv a b (p3071 a b)
theorem p3073 : (c1033 a b) * TCGen.eval a b TCGen.a = (c1034 a b) := rfl
theorem p3074 : (c1034 a b) * TCGen.eval a b TCGen.A = (c1033 a b) := tc_inv a b (p3073 a b)
theorem p3075 : (c1034 a b) * TCGen.eval a b TCGen.B = (c1035 a b) := rfl
theorem p3076 : (c1035 a b) * TCGen.eval a b TCGen.b = (c1034 a b) := tc_inv a b (p3075 a b)
theorem p3077 : (c1035 a b) * TCGen.eval a b TCGen.a = (c970 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p337 a b)) (p2841 a b)) (p3071 a b)) (p3073 a b)) (p3075 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p33 a b)) (p31 a b)) (p87 a b)) (p605 a b)) (p2911 a b)) rfl
theorem p3078 : (c970 a b) * TCGen.eval a b TCGen.A = (c1035 a b) := tc_inv a b (p3077 a b)
theorem p3079 : (c383 a b) * TCGen.eval a b TCGen.b = (c1036 a b) := rfl
theorem p3080 : (c1036 a b) * TCGen.eval a b TCGen.B = (c383 a b) := tc_inv a b (p3079 a b)
theorem p3081 : (c1036 a b) * TCGen.eval a b TCGen.a = (c1017 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p2702 a b)) (p321 a b)) (p988 a b)) (p990 a b)) (p3079 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p2688 a b)) (p314 a b)) (p2673 a b)) (p2805 a b)) (p3030 a b)) rfl
theorem p3082 : (c1017 a b) * TCGen.eval a b TCGen.A = (c1036 a b) := tc_inv a b (p3081 a b)
theorem p3083 : (c382 a b) * TCGen.eval a b TCGen.B = (c1037 a b) := rfl
theorem p3084 : (c1037 a b) * TCGen.eval a b TCGen.b = (c382 a b) := tc_inv a b (p3083 a b)
theorem p3085 : (c1037 a b) * TCGen.eval a b TCGen.B = (c1038 a b) := rfl
theorem p3086 : (c1038 a b) * TCGen.eval a b TCGen.b = (c1037 a b) := tc_inv a b (p3085 a b)
theorem p3087 : (c1038 a b) * TCGen.eval a b TCGen.a = (c1026 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p36 a b)) (p268 a b)) (p988 a b)) (p3083 a b)) (p3085 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p33 a b)) (p311 a b)) (p2673 a b)) (p2779 a b)) (p3052 a b)) rfl
theorem p3089 : (c1022 a b) * TCGen.eval a b TCGen.a = (c1039 a b) := rfl
theorem p3090 : (c1039 a b) * TCGen.eval a b TCGen.A = (c1022 a b) := tc_inv a b (p3089 a b)
theorem p3091 : (c1039 a b) * TCGen.eval a b TCGen.a = (c1040 a b) := rfl
theorem p3092 : (c1040 a b) * TCGen.eval a b TCGen.A = (c1039 a b) := tc_inv a b (p3091 a b)
theorem p3093 : (c1040 a b) * TCGen.eval a b TCGen.a = (c1041 a b) := rfl
theorem p3094 : (c1041 a b) * TCGen.eval a b TCGen.A = (c1040 a b) := tc_inv a b (p3093 a b)
theorem p3095 : (c1041 a b) * TCGen.eval a b TCGen.b = (c1042 a b) := rfl
theorem p3096 : (c1042 a b) * TCGen.eval a b TCGen.B = (c1041 a b) := tc_inv a b (p3095 a b)
theorem p3097 : (c1042 a b) * TCGen.eval a b TCGen.a = (c1043 a b) := rfl
theorem p3098 : (c1043 a b) * TCGen.eval a b TCGen.A = (c1042 a b) := tc_inv a b (p3097 a b)
theorem p3099 : (c1043 a b) * TCGen.eval a b TCGen.a = (c1044 a b) := rfl
theorem p3100 : (c1044 a b) * TCGen.eval a b TCGen.A = (c1043 a b) := tc_inv a b (p3099 a b)
theorem p3101 : (c1044 a b) * TCGen.eval a b TCGen.a = (c1045 a b) := rfl
theorem p3102 : (c1045 a b) * TCGen.eval a b TCGen.A = (c1044 a b) := tc_inv a b (p3101 a b)
theorem p3103 : (c1045 a b) * TCGen.eval a b TCGen.b = (c1046 a b) := rfl
theorem p3104 : (c1046 a b) * TCGen.eval a b TCGen.B = (c1045 a b) := tc_inv a b (p3103 a b)
theorem p3105 : (c1046 a b) * TCGen.eval a b TCGen.a = (c981 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p337 a b)) (p1076 a b)) (p3042 a b)) (p3089 a b)) (p3091 a b)) (p3093 a b)) (p3095 a b)) (p3097 a b)) (p3099 a b)) (p3101 a b)) (p3103 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p2688 a b)) (p2675 a b)) (p2938 a b)) rfl
theorem p3106 : (c981 a b) * TCGen.eval a b TCGen.A = (c1046 a b) := tc_inv a b (p3105 a b)
theorem p3107 : (c215 a b) * TCGen.eval a b TCGen.a = (c1047 a b) := rfl
theorem p3108 : (c1047 a b) * TCGen.eval a b TCGen.A = (c215 a b) := tc_inv a b (p3107 a b)
theorem p3109 : (c1047 a b) * TCGen.eval a b TCGen.a = (c1048 a b) := rfl
theorem p3110 : (c1048 a b) * TCGen.eval a b TCGen.A = (c1047 a b) := tc_inv a b (p3109 a b)
theorem p3111 : (c1048 a b) * TCGen.eval a b TCGen.B = (c1049 a b) := rfl
theorem p3112 : (c1049 a b) * TCGen.eval a b TCGen.b = (c1048 a b) := tc_inv a b (p3111 a b)
theorem p3113 : (c1049 a b) * TCGen.eval a b TCGen.a = (c984 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p337 a b)) (p1076 a b)) (p2659 a b)) (p557 a b)) (p3107 a b)) (p3109 a b)) (p3111 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p33 a b)) (p31 a b)) (p87 a b)) (p182 a b)) (p1903 a b)) (p2743 a b)) (p2950 a b)) rfl
theorem p3114 : (c984 a b) * TCGen.eval a b TCGen.A = (c1049 a b) := tc_inv a b (p3113 a b)
theorem p3115 : (c1029 a b) * TCGen.eval a b TCGen.b = (c436 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p337 a b)) (p974 a b)) (p976 a b)) (p977 a b)) (p3061 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p36 a b)) (p71 a b)) (p1067 a b)) (p1066 a b)) (p1094 a b)) (p1198 a b)) (p1344 a b)) (p1343 a b)) rfl
theorem p3116 : (c436 a b) * TCGen.eval a b TCGen.B = (c1029 a b) := tc_inv a b (p3115 a b)
theorem p3117 : (c376 a b) * TCGen.eval a b TCGen.b = (c1050 a b) := rfl
theorem p3118 : (c1050 a b) * TCGen.eval a b TCGen.B = (c376 a b) := tc_inv a b (p3117 a b)
theorem p3119 : (c1050 a b) * TCGen.eval a b TCGen.a = (c1051 a b) := rfl
theorem p3120 : (c1051 a b) * TCGen.eval a b TCGen.A = (c1050 a b) := tc_inv a b (p3119 a b)
theorem p3121 : (c1051 a b) * TCGen.eval a b TCGen.a = (c1052 a b) := rfl
theorem p3122 : (c1052 a b) * TCGen.eval a b TCGen.A = (c1051 a b) := tc_inv a b (p3121 a b)
theorem p3123 : (c1052 a b) * TCGen.eval a b TCGen.b = (c1053 a b) := rfl
theorem p3124 : (c1053 a b) * TCGen.eval a b TCGen.B = (c1052 a b) := tc_inv a b (p3123 a b)
theorem p3125 : (c1053 a b) * TCGen.eval a b TCGen.b = (c1054 a b) := rfl
theorem p3126 : (c1054 a b) * TCGen.eval a b TCGen.B = (c1053 a b) := tc_inv a b (p3125 a b)
theorem p3127 : (c1054 a b) * TCGen.eval a b TCGen.a = (c1055 a b) := rfl
theorem p3128 : (c1055 a b) * TCGen.eval a b TCGen.A = (c1054 a b) := tc_inv a b (p3127 a b)
theorem p3129 : (c1055 a b) * TCGen.eval a b TCGen.a = (c1056 a b) := rfl
theorem p3130 : (c1056 a b) * TCGen.eval a b TCGen.A = (c1055 a b) := tc_inv a b (p3129 a b)
theorem p3131 : (c1056 a b) * TCGen.eval a b TCGen.b = (c1057 a b) := rfl
theorem p3132 : (c1057 a b) * TCGen.eval a b TCGen.B = (c1056 a b) := tc_inv a b (p3131 a b)
theorem p3133 : (c1057 a b) * TCGen.eval a b TCGen.b = (c928 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p337 a b)) (p974 a b)) (p3117 a b)) (p3119 a b)) (p3121 a b)) (p3123 a b)) (p3125 a b)) (p3127 a b)) (p3129 a b)) (p3131 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p2688 a b)) (p314 a b)) (p2673 a b)) (p2776 a b)) rfl
theorem p3134 : (c928 a b) * TCGen.eval a b TCGen.B = (c1057 a b) := tc_inv a b (p3133 a b)
theorem p3135 : (c1033 a b) * TCGen.eval a b TCGen.B = (c1058 a b) := rfl
theorem p3136 : (c1058 a b) * TCGen.eval a b TCGen.b = (c1033 a b) := tc_inv a b (p3135 a b)
theorem p3137 : (c1058 a b) * TCGen.eval a b TCGen.A = (c1059 a b) := rfl
theorem p3138 : (c1059 a b) * TCGen.eval a b TCGen.a = (c1058 a b) := tc_inv a b (p3137 a b)
theorem p3139 : (c1058 a b) * TCGen.eval a b TCGen.a = (c1060 a b) := rfl
theorem p3140 : (c1060 a b) * TCGen.eval a b TCGen.A = (c1058 a b) := tc_inv a b (p3139 a b)
theorem p3141 : (c1060 a b) * TCGen.eval a b TCGen.B = (c1061 a b) := rfl
theorem p3142 : (c1061 a b) * TCGen.eval a b TCGen.b = (c1060 a b) := tc_inv a b (p3141 a b)
theorem p3143 : (c1061 a b) * TCGen.eval a b TCGen.A = (c1062 a b) := rfl
theorem p3144 : (c1062 a b) * TCGen.eval a b TCGen.a = (c1061 a b) := tc_inv a b (p3143 a b)
theorem p3145 : (c1062 a b) * TCGen.eval a b TCGen.a = (c545 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p337 a b)) (p2841 a b)) (p2839 a b)) (p2838 a b)) (p3071 a b)) (p3135 a b)) (p3137 a b)) (p3138 a b)) (p3139 a b)) (p3141 a b)) (p3143 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p2702 a b)) (p1598 a b)) rfl
theorem p3146 : (c1061 a b) = (c545 a b) := tc_col a b rfl (p3144 a b) (p3145 a b)
theorem p3147 : (c545 a b) = (c1061 a b) := tc_sym (p3146 a b)
theorem p3148 : (c1061 a b) = (c545 a b) := tc_sym (p3147 a b)
theorem p3149 : (c545 a b) = (c1061 a b) := tc_sym (p3148 a b)
theorem p3150 : (c545 a b) * TCGen.eval a b TCGen.A = (c1062 a b) := tc_cong a b (p3149 a b) (p3143 a b) rfl
theorem p3151 : (c1062 a b) * TCGen.eval a b TCGen.a = (c545 a b) := tc_inv a b (p3150 a b)
theorem p3152 : (c545 a b) = (c1061 a b) := tc_sym (p3148 a b)
theorem p3153 : (c546 a b) = (c1060 a b) := tc_col a b (p3152 a b) (p2704 a b) (p3142 a b)
theorem p3154 : (c1060 a b) = (c546 a b) := tc_sym (p3153 a b)
theorem p3155 : (c546 a b) = (c1060 a b) := tc_sym (p3154 a b)
theorem p3156 : (c546 a b) * TCGen.eval a b TCGen.A = (c1058 a b) := tc_cong a b (p3155 a b) (p3140 a b) rfl
theorem p3157 : (c1058 a b) * TCGen.eval a b TCGen.a = (c546 a b) := tc_inv a b (p3156 a b)
theorem p3158 : (c953 a b) * TCGen.eval a b TCGen.B = (c1063 a b) := rfl
theorem p3159 : (c1063 a b) * TCGen.eval a b TCGen.b = (c953 a b) := tc_inv a b (p3158 a b)
theorem p3160 : (c1063 a b) * TCGen.eval a b TCGen.a = (c1064 a b) := rfl
theorem p3162 : (c1064 a b) * TCGen.eval a b TCGen.a = (c1065 a b) := rfl
theorem p3164 : (c1065 a b) * TCGen.eval a b TCGen.B = (c1066 a b) := rfl
theorem p3166 : (c1066 a b) * TCGen.eval a b TCGen.B = (c1067 a b) := rfl
theorem p3167 : (c1067 a b) * TCGen.eval a b TCGen.b = (c1066 a b) := tc_inv a b (p3166 a b)
theorem p3168 : (c1067 a b) * TCGen.eval a b TCGen.a = (c1068 a b) := rfl
theorem p3169 : (c1068 a b) * TCGen.eval a b TCGen.A = (c1067 a b) := tc_inv a b (p3168 a b)
theorem p3170 : (c1068 a b) * TCGen.eval a b TCGen.a = (c1069 a b) := rfl
theorem p3171 : (c1069 a b) * TCGen.eval a b TCGen.A = (c1068 a b) := tc_inv a b (p3170 a b)
theorem p3172 : (c1069 a b) * TCGen.eval a b TCGen.B = (c956 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p337 a b)) (p2841 a b)) (p3158 a b)) (p3160 a b)) (p3162 a b)) (p3164 a b)) (p3166 a b)) (p3168 a b)) (p3170 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p33 a b)) (p311 a b)) (p2673 a b)) (p2776 a b)) (p2849 a b)) rfl
theorem p3173 : (c956 a b) * TCGen.eval a b TCGen.b = (c1069 a b) := tc_inv a b (p3172 a b)
theorem p3174 : (c1027 a b) * TCGen.eval a b TCGen.B = (c1070 a b) := rfl
theorem p3175 : (c1070 a b) * TCGen.eval a b TCGen.b = (c1027 a b) := tc_inv a b (p3174 a b)
theorem p3176 : (c1070 a b) * TCGen.eval a b TCGen.a = (c1071 a b) := rfl
theorem p3177 : (c1071 a b) * TCGen.eval a b TCGen.A = (c1070 a b) := tc_inv a b (p3176 a b)
theorem p3178 : (c1071 a b) * TCGen.eval a b TCGen.b = (c1072 a b) := rfl
theorem p3179 : (c1072 a b) * TCGen.eval a b TCGen.B = (c1071 a b) := tc_inv a b (p3178 a b)
theorem p3180 : (c1072 a b) * TCGen.eval a b TCGen.a = (c1073 a b) := rfl
theorem p3181 : (c1073 a b) * TCGen.eval a b TCGen.A = (c1072 a b) := tc_inv a b (p3180 a b)
theorem p3182 : (c1073 a b) * TCGen.eval a b TCGen.B = (c1074 a b) := rfl
theorem p3183 : (c1074 a b) * TCGen.eval a b TCGen.b = (c1073 a b) := tc_inv a b (p3182 a b)
theorem p3184 : (c1074 a b) * TCGen.eval a b TCGen.a = (c659 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p2702 a b)) (p3055 a b)) (p3174 a b)) (p3176 a b)) (p3178 a b)) (p3180 a b)) (p3182 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p33 a b)) (p31 a b)) (p90 a b)) (p76 a b)) (p409 a b)) (p1750 a b)) (p1967 a b)) rfl
theorem p3185 : (c659 a b) * TCGen.eval a b TCGen.A = (c1074 a b) := tc_inv a b (p3184 a b)
theorem p3186 : (c546 a b) * TCGen.eval a b TCGen.a = (c1075 a b) := rfl
theorem p3187 : (c1075 a b) * TCGen.eval a b TCGen.A = (c546 a b) := tc_inv a b (p3186 a b)
theorem p3188 : (c1075 a b) * TCGen.eval a b TCGen.b = (c1076 a b) := rfl
theorem p3189 : (c1076 a b) * TCGen.eval a b TCGen.B = (c1075 a b) := tc_inv a b (p3188 a b)
theorem p3190 : (c1076 a b) * TCGen.eval a b TCGen.A = (c1077 a b) := rfl
theorem p3191 : (c1077 a b) * TCGen.eval a b TCGen.a = (c1076 a b) := tc_inv a b (p3190 a b)
theorem p3192 : (c1077 a b) * TCGen.eval a b TCGen.b = (c1078 a b) := rfl
theorem p3193 : (c1078 a b) * TCGen.eval a b TCGen.B = (c1077 a b) := tc_inv a b (p3192 a b)
theorem p3194 : (c1078 a b) * TCGen.eval a b TCGen.a = (c1079 a b) := rfl
theorem p3195 : (c1079 a b) * TCGen.eval a b TCGen.A = (c1078 a b) := tc_inv a b (p3194 a b)
theorem p3196 : (c1079 a b) * TCGen.eval a b TCGen.b = (c1080 a b) := rfl
theorem p3197 : (c1080 a b) * TCGen.eval a b TCGen.B = (c1079 a b) := tc_inv a b (p3196 a b)
theorem p3198 : (c1080 a b) * TCGen.eval a b TCGen.A = (c1081 a b) := rfl
theorem p3199 : (c1081 a b) * TCGen.eval a b TCGen.a = (c1080 a b) := tc_inv a b (p3198 a b)
theorem p3200 : (c1081 a b) * TCGen.eval a b TCGen.b = (c1082 a b) := rfl
theorem p3201 : (c1082 a b) * TCGen.eval a b TCGen.B = (c1081 a b) := tc_inv a b (p3200 a b)
theorem p3202 : (c1082 a b) * TCGen.eval a b TCGen.a = (c909 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p2702 a b)) (p1598 a b)) (p2704 a b)) (p3186 a b)) (p3188 a b)) (p3190 a b)) (p3192 a b)) (p3194 a b)) (p3196 a b)) (p3198 a b)) (p3200 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p2688 a b)) (p2715 a b)) (p2723 a b)) rfl
theorem p3203 : (c909 a b) * TCGen.eval a b TCGen.A = (c1082 a b) := tc_inv a b (p3202 a b)
theorem p3204 : (c544 a b) * TCGen.eval a b TCGen.a = (c1083 a b) := rfl
theorem p3205 : (c1083 a b) * TCGen.eval a b TCGen.A = (c544 a b) := tc_inv a b (p3204 a b)
theorem p3206 : (c1083 a b) * TCGen.eval a b TCGen.b = (c1084 a b) := rfl
theorem p3207 : (c1084 a b) * TCGen.eval a b TCGen.B = (c1083 a b) := tc_inv a b (p3206 a b)

end BurnsideFiniteness.B24
